#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, proof, proof-sketch, reference-note, solution, lean-source, prerequisites, recall
#import "/notes/parts/03-logic-computability/lib.typ": reading-guide
#import "/notes/common/lean.typ": lean-snippet

= Arithmetization, Representability, and Incompleteness <ch06-inc>

Part I #part-ref(<co8>, [Chapter 8]) proved that first-order logic is *complete*: every sentence valid across all models admits a finite formal derivation. Completeness settles logical validity across arbitrary structures, yet it leaves unanswered a far sharper question about a single fixed theory such as Peano arithmetic (`PA`) aimed at the standard natural numbers $NN$. If we choose an effective list of arithmetic axioms that are true in $NN$, can that axiom system decide *every* sentence of $L_A$---proving either $A$ or $not A$?

@ch05 already hinted at an obstruction: no algorithm can decide the halting problem (@ch05-thm-halting-undecidable). If a formal arithmetic theory can express statements about halting computations---and about its own finite derivations coded as numbers---then any complete, computably axiomatized arithmetic would turn proof enumeration into a halting decider. Can arithmetic really talk about its own proofs, and if it can, can a consistent arithmetic theory ever certify its own consistency?

#prerequisites[
  - *Formal Part I Core:* First-order structures, Tarski satisfaction, finite derivations, soundness, completeness, compactness, and the deduction theorem from Part I #part-ref(<co7>, [Chapter 7]) and #part-ref(<co8>, [Chapter 8]) (#part-ref(<ch02-def-satisfies>, [satisfaction]), #part-ref(<ch03-thm-deduction>, [the deduction theorem]), #part-ref(<ch04-thm-completeness-fo>, [completeness]), #part-ref(<ch04-thm-compactness>, [compactness])).
  - *Formal Part III Core:* Theories, $L_A$, PRA, PA, Robinson arithmetic Q, and Q's numeral computations from @ch06 (@ch06-def-theory, @ch06-def-arith-language, @ch06-def-pra, @ch06-def-pa, @ch06-def-q, @ch06-lem-q-numerals); primitive recursive functions, bounded search, Kleene normal form, and undecidability of halting from @ch05 (@ch05-thm-bounded-search, @ch05-thm-normal-form, @ch05-thm-ce-characterizations, @ch05-thm-halting-undecidable).
  - *Informal intuition (for motivation only):* Self-referential sentences ("this sentence is not provable") and representing syntax trees by integer tags motivate the diagonal construction without entering Core proofs.
]

#reading-guide((
  ([Bounded formulas, $Delta_0$ satisfaction, $Sigma_1$-completeness], [MLC #("\u{00A7}")10.5, #("\u{00A7}")12.1], [LAMR #("\u{00A7}")13.2], [---]),
  ("Representability of computable relations and functions in Q", [MLC #("\u{00A7}")10.2, #("\u{00A7}")12.1], [---], [---]),
  ("G\u{00F6}del numbering and effective syntax coding", [MLC #("\u{00A7}")8.3, #("\u{00A7}")10.5, #("\u{00A7}")12.2], [---], [TPIL #("\u{00A7}")8.3--8.5]),
  ("The diagonal lemma and G\u{00F6}del's first incompleteness theorem", [MLC #("\u{00A7}")12.2--12.3], [LAMR #("\u{00A7}")14.4], [---]),
  ("Rosser's theorem and Tarski's undefinability of truth", [MLC #("\u{00A7}")10.5, #("\u{00A7}")12.3], [---], [---]),
  ("Derivability conditions, second incompleteness, and L\u{00F6}b's theorem", [MLC #("\u{00A7}")12.4], [---], [---]),
))

== Arithmetization and Representability

Arithmetization translates logic into arithmetic in two stages: first, encode
terms, formulas, and finite derivations as natural numbers so that syntactic
operations become primitive recursive functions; second, translate those
primitive recursive and computable relations back into $L_A$-formulas whose
numeral instances Robinson arithmetic Q provably decides.

#recall("Q's numeral machinery and Kleene normal form")[
  By @ch06-lem-q-numerals, Robinson arithmetic Q (@ch06-def-q) computes all
  numeral sums and products, distinguishes unequal numerals, and expands bounded
  inequalities $x <= overline(n)$ into finite disjunctions $x = overline(0) or dots or x = overline(n)$.
  By Kleene's normal form (@ch05-thm-normal-form), halting is an existential
  quantifier $exists s, T(e, vec(x), s)$ over a primitive recursive predicate $T$.
]

== Definability, Representability, and $Sigma_1$-Completeness

Semantic definability in $NN$ requires only that a formula hold of the right
tuples in the standard model; *representability* in a theory $T$ requires $T$
to prove every true numeral instance and refute every false one. To connect
computation with provability, we begin with formulas whose quantifiers are all
bounded by terms.

#definition([Bounded and $Sigma_1$ formulas])[
  The $Delta_0$ formulas of $L_A$ are the least class containing the atomic
  formulas and closed under $not$, $and$, $or$, $->$ and the *bounded*
  quantifiers $forall x < t, A$ and $exists x < t, A$, where $t$ is a term not
  containing $x$ (with $x < t$ meaning $"succ"(x) <= t$):
  $
    (forall x < t, A) &:= forall x, (x < t -> A), \
    (exists x < t, A) &:= exists x, (x < t and A).
  $
  A formula is $Sigma_1$ if it has the form $exists vec(x), B$ with
  $B in Delta_0$, and $Pi_1$ if it is the negation $not phi$ of a $Sigma_1$
  formula $phi$:
  $
    Sigma_1 = {exists vec(x), B | B in Delta_0}, quad
    Pi_1 = {not phi | phi in Sigma_1}.
  $
  A relation on $NN$ is $Delta_0$ or $Sigma_1$ if it is defined in $NN$ by a
  formula of that class.
] <ch06-def-delta0>

The bounded quantifier is the arithmetic counterpart of the bounded search of
@ch05: it checks only finitely many candidates below $t$, so its truth value
is decidable and verifiable in Q without induction. Note the syntactic
restriction that $x$ must not occur in the bounding term $t$: allowing $x$ inside
$t$ (such as $exists x < x + 1, A$) would defeat finite unwinding.

#example([Examples of $Delta_0$ and $Sigma_1$ formulas])[
  In $L_A$, the divisibility relation "$x$ divides $y$" is expressed by
  $exists z < "succ"(y), (x dot z = y)$ (written shorthand as
  $exists z <= y, (x dot z = y)$, since $z <= y <-> z < "succ"(y)$ for
  numerals). Because the sole quantifier is bounded by a term not containing
  $z$, divisibility is $Delta_0$. Likewise, primality is $Delta_0$:
  $ overline(1) < x and forall d < x, (overline(1) < d -> not exists q < "succ"(x), (d dot q = x)). $
  To see why Q decides closed $Delta_0$ formulas, take the true sentence
  $exists x < overline(4), (x dot x = overline(9))$. By @ch06-lem-q-numerals (i) and (iv),
  $x = overline(3)$ satisfies $x < overline(4)$ (since $"succ"(overline(3)) = overline(4) <= overline(4)$)
  and $overline(3) dot overline(3) = overline(9)$, so Q proves the sentence. By contrast, a
  formula such as $exists s, T(overline(e), overline(x), s)$ searches over all $s in NN$
  with no upper bound; it is $Sigma_1$, not $Delta_0$.
] <ch06-ex-delta0-q>

#lemma([$Delta_0$ truth is primitive recursive])[
  There is a primitive recursive predicate $"Sat"_0$ such that for every
  $Delta_0$ formula $B(vec(x))$ and every tuple $vec(n)$,
  $"Sat"_0 (overline(B), overline(vec(n)))$ holds if and only if
  $B(overline(vec(n)))$ is true in $NN$:
  $
    forall B(vec(x)) in Delta_0, forall vec(n) in NN^k, quad
    ("Sat"_0 (overline(B), overline(vec(n))) <=> NN models B(overline(vec(n)))).
  $
  Consequently the set of true $Delta_0$ sentences is primitive recursive.
] <ch06-lem-delta0-sat>

#proof-sketch[
  The evaluation of a term at a tuple of numerals is primitive recursive by
  recursion on the term. For formulas, proceed by recursion on the code of $B$:
  the atomic case is evaluation and comparison; the connectives are Boolean
  operations on characteristic functions; and a bounded quantifier
  $exists x < overline(k), A$ is a bounded disjunction
  $A(0) or dots or A(overline(k-1))$, which is primitive recursive by the bounded sums
  of @ch05. The recursion is on the code, and the codes of subformulas are
  smaller, so this is recursion along a measure. What is omitted here is the
  coding verification that PRA proves the recursive specification of $"Sat"_0$;
  see MLC #("\u{00A7}")10.5, Theorem 10.5.1, which supplies the exact form needed for the
  second incompleteness theorem.
]

Even better, Robinson arithmetic Q settles every closed $Delta_0$ sentence by
unfolding bounded quantifiers into finite disjunctions and conjunctions via
@ch06-lem-q-numerals.

#lemma([Q proves every true $Delta_0$ sentence])[
  If $B$ is a $Delta_0$ sentence and $B$ is true in $NN$, then $Q tack.r B$.
] <ch06-lem-q-delta0>

*Proof strategy.* Prove a slightly stronger symmetric statement by induction on
the syntactic complexity of a $Delta_0$ sentence $B$: if $B$ is true in $NN$ then
$Q tack.r B$, and if $B$ is false in $NN$ then $Q tack.r not B$. Closed atomic
sentences reduce to numeral equations or inequalities via @ch06-lem-q-numerals,
while bounded quantifiers expand into finite Boolean combinations of numeral
instances.

#proof[
  We show by induction on logical complexity (the formation tree ignoring term length) that
  $NN models B ==> Q tack.r B$ and $NN models not B ==> Q tack.r not B$. First
  observe that for every closed term $t$ of $L_A$ with standard value $n in NN$,
  induction on $t$ together with @ch06-lem-q-numerals (i) yields
  $Q tack.r t = overline(n)$.

  For an atomic sentence $s = t$, let $s^NN = m$ and $t^NN = n$. If $m = n$,
  $Q tack.r s = overline(m) = overline(n) = t$; if $m != n$, @ch06-lem-q-numerals (ii)
  gives $Q tack.r overline(m) != overline(n)$ and hence $Q tack.r not (s = t)$. For an
  atomic sentence $s <= t$, if $m <= n$ then @ch06-lem-q-numerals (iii) gives
  $Q tack.r s <= t$; if $m > n$ then @ch06-lem-q-numerals (iv) turns
  $overline(m) <= overline(n)$ into $overline(m) = overline(0) or dots or overline(m) = overline(n)$, every
  disjunct of which is refuted by (ii), so $Q tack.r not (s <= t)$.

  For negation, if $NN models not B$ then $Q tack.r not B$ by the induction
  hypothesis; if $NN models not (not B)$ then $NN models B$, so $Q tack.r B$
  and classical propositional logic gives $Q tack.r not not B$. Conjunction,
  disjunction, and implication likewise follow from the induction hypotheses by
  propositional logic.

  Finally, consider $exists x < t, A(x)$, where $t$ is a closed term with
  standard value $k in NN$, so $Q tack.r t = overline(k)$. Recall that $x < overline(k)$
  abbreviates $"succ"(x) <= overline(k)$. By @ch06-lem-q-numerals (iv) applied to
  $"succ"(x) <= overline(k)$, Q proves
  $
    "succ"(x) <= overline(k) <-> ("succ"(x) = overline(0) or "succ"(x) = overline(1) or dots or "succ"(x) = overline(k)).
  $
  If $k = 0$, the disjunction has only $"succ"(x) = 0$, which Q's axiom 2
  refutes for all $x$, so $Q tack.r not exists x < overline(0), A(x)$, matching
  falsity in $NN$. If $k > 0$, axiom 2 rules out $"succ"(x) = overline(0)$ and
  axiom 1 replaces $"succ"(x) = "succ"(overline(i))$ by $x = overline(i)$, yielding
  $
    Q tack.r x < overline(k) <-> (x = overline(0) or dots or x = overline(k-1)).
  $
  If $exists x < t, A(x)$ is true in $NN$, then $A(overline(i))$ is true for some
  $i < k$, so $Q tack.r A(overline(i))$ by induction on logical complexity:
  replacing a variable by a numeral adds no connective or quantifier. Also
  $Q tack.r overline(i) < t$ gives $Q tack.r exists x < t, A(x)$. If it is false in
  $NN$, then $Q tack.r not A(overline(i))$ for all $i < k$; combining this with
  $x < t -> (x = overline(0) or dots or x = overline(k-1))$ proves
  $Q tack.r forall x, not (x < t and A(x))$, i.e. $Q tack.r not exists x < t, A(x)$.
  The bounded universal $forall x < t, A(x)$ is equivalent to
  $not exists x < t, not A(x)$ and follows identically.
]

Existential introduction now lifts completeness for $Delta_0$ sentences directly
to true existential statements.

#theorem([$Sigma_1$-completeness of Q])[
  If $A$ is a true $Sigma_1$ sentence, then $Q tack.r A$.
] <ch06-thm-sigma1-complete>

#proof[
  Write $A$ as $exists x_0 dots exists x_(k-1), B(x_0, dots, x_(k-1))$ with $B$ in
  $Delta_0$. Since $A$ is true, there are numerals $overline(n_0), dots, overline(n_(k-1))$
  with $B(overline(n_0), dots, overline(n_(k-1)))$ true. That is a true $Delta_0$ sentence,
  so $Q tack.r B(overline(n_0), dots, overline(n_(k-1)))$ by @ch06-lem-q-delta0. Existential
  introduction in first-order logic then gives
  $Q tack.r exists x_0 dots exists x_(k-1), B$, which is $A$.
]

@ch06-thm-sigma1-complete (MLC Theorem 12.1.7) bridges truth and provability for
existential witnesses: any true $Sigma_1$ sentence---in particular, any halting
computation expressed via Kleene's normal form---is provable in Q. Notice the
asymmetry: a *false* $Sigma_1$ sentence need not be *refutable* in Q, because
refuting $exists x, B(x)$ requires proving the universal $forall x, not B(x)$,
which can fail in nonstandard models of Q.

#definition("Representable relation")[
  Let $T$ be a theory in a language containing $0$ and $"succ"$. A $k$-ary
  relation $R$ on $NN$ is _representable in $T$_ if there is a formula
  $A(x_0, dots, x_(k-1))$ that proves every true numeral instance and refutes
  every false one:
  $
    exists A(x_0, dots, x_(k-1)), forall vec(n) in NN^k, quad
    &(R(vec(n)) ==> T tack.r A(overline(vec(n)))) \
    &"and " (not R(vec(n)) ==> T tack.r not A(overline(vec(n)))).
  $
] <ch06-def-representable-relation>

Representability is strictly an instance-by-instance condition: over a sound
theory $T$ it is stronger than definability in $NN$ (since $T$ must decide
every numeral tuple), yet it does not require $T$ to prove universal laws about
$R$.

#example("Representing evenness versus mere definability")[
  The relation "$x$ is even" is represented in Q by
  $A(x) := exists y < "succ"(x), (x = overline(2) dot y)$. For $x = 4$, $A(overline(4))$
  is a true $Delta_0$ sentence witnessed by $y = overline(2)$, so $Q tack.r A(overline(4))$;
  for $x = 3$, $A(overline(3))$ is a false $Delta_0$ sentence (testing
  $y = overline(0), overline(1), overline(2), overline(3)$ gives $0, 2, 4, 6 != 3$), so
  $Q tack.r not A(overline(3))$ by @ch06-lem-q-delta0. By contrast, a $Sigma_1$
  formula $exists y, B(x, y)$ that fails for $x = 3$ is *not* automatically
  refuted by Q unless we can also handle unbounded $y$---which is why
  @ch06-thm-computable-representable compares witnesses below a bound.
] <ch06-ex-representable>

Before proving that every computable relation is representable in Q, isolate a
quick ordering lemma in Q that handles arbitrary variables $y$ relative to a
fixed numeral $overline(m)$. Even though Q cannot prove total order $forall x forall y, (x <= y or y <= x)$
for two *variables*, it proves comparability against any *numeral*.

#lemma("Numeral comparability in Q")[
  For every $m in NN$, $Q tack.r y <= overline(m) or overline(m) <= y$.
] <ch06-lem-q-compare>

*Proof strategy.* Induct on $m$ in the metalanguage. Axiom 4 gives $y + 0 = y$
so $overline(0) <= y$ always holds; at step $m$, use axiom 3 to split $y = 0$ from
$y = "succ"(y_1)$, apply the induction hypothesis to $y_1$, and move $"succ"$
onto the right summand using axiom 4 ($z + "succ"(overline(m-1)) = "succ"(z + overline(m-1))$).

#proof[
  Induct on $m in NN$. For $m = 0$, axiom 4 gives $y + 0 = y$, so
  $exists z, (z + overline(0) = y)$ holds with $z = y$; hence $Q tack.r overline(0) <= y$
  and thus $Q tack.r y <= overline(0) or overline(0) <= y$.

  Suppose the claim holds for $m$. Work in Q to show
  $y <= overline(m+1) or overline(m+1) <= y$. Split on $y = 0$ versus $y != 0$. If
  $y = 0$, then $y <= overline(m+1)$ by @ch06-lem-q-numerals (iii). If $y != 0$,
  axiom 3 yields $y_1$ with $y = "succ"(y_1)$. Applying the induction
  hypothesis to $y_1$ gives $y_1 <= overline(m) or overline(m) <= y_1$. In the first
  subcase, @ch06-lem-q-numerals (iv) yields $y_1 = overline(0) or dots or y_1 = overline(m)$,
  whence $y = "succ"(y_1) = overline(1) or dots or y = overline(m+1)$ and thus
  $y <= overline(m+1)$ by (iii). In the second subcase, $z + overline(m) = y_1$ for some
  $z$; by axiom 4,
  $ z + overline(m+1) = z + "succ"(overline(m)) = "succ"(z + overline(m)) = "succ"(y_1) = y, $
  witnessing $overline(m+1) <= y$. Hence $Q tack.r y <= overline(m+1) or overline(m+1) <= y$.
]

#theorem("Every computable relation is representable in Q")[
  If $R$ is a computable $k$-ary relation then $R$ is representable in $Q$.
] <ch06-thm-computable-representable>

*Proof strategy.* Define both $R$ and its complement by $Sigma_1$ formulas
$exists y, B(vec(x), y)$ and $exists z, C(vec(x), z)$, and form the
witness-comparison formula $A(vec(x))$ asserting that a witness $y$ for $B$
precedes every counterwitness $z$ for $C$. Positive instances follow from
$Sigma_1$-completeness (@ch06-thm-sigma1-complete), while negative instances
use @ch06-lem-q-compare against a true counterwitness $overline(m)$ to refute $A$
for every $y$ without induction.

#proof[
  A computable relation is $Sigma_1$: MLC #("\u{00A7}")10.2, Theorem 10.2.10 proves that
  every primitive recursive function is $Sigma_1$-definable, and a computable
  relation is $Sigma_1$-definable by the normal-form theorem of @ch05. Since
  both $R$ and $not R$ are computable, there are $Delta_0$ formulas
  $B(vec(x), y)$ and $C(vec(x), z)$ such that, for every tuple $vec(n)$,
  $
    R(vec(n)) <-> exists y, B(vec(n), y) quad "and" quad not R(vec(n)) <-> exists z, C(vec(n), z),
  $
  both right-hand sides interpreted in $NN$. Set
  $
    A(vec(x)) := exists y, (B(vec(x), y) and not exists z <= y, C(vec(x), z)),
  $
  which says that there is a witness for $R(vec(x))$ and no smaller witness for
  its falsehood. Because $z <= y$ abbreviates $z < "succ"(y)$, the subformula
  $exists z <= y, C(vec(x), z)$ is $Delta_0$, so $A(vec(x))$ is $Sigma_1$.

  Suppose first that $R(vec(n))$ holds. Then some $y_0$ satisfies
  $B(vec(n), y_0)$, and no $z$ satisfies $C(vec(n), z)$ at all, since
  $R(vec(n))$ excludes the second equivalence. Hence $A(vec(n))$ is a true
  $Sigma_1$ sentence, and $Q tack.r A(overline(vec(n)))$ by
  @ch06-thm-sigma1-complete.

  Suppose instead that $R(vec(n))$ fails. Then there is $m in NN$ with
  $C(vec(n), m)$ true, and for every $i in NN$ the sentence $B(vec(n), overline(i))$
  is false. We show
  $
    Q tack.r forall y, (B(overline(vec(n)), y) -> exists z <= y, C(overline(vec(n)), z)),
  $
  which is equivalent to $not A(overline(vec(n)))$. Work in Q and let $y$ be
  arbitrary. By @ch06-lem-q-compare, Q proves $y <= overline(m) or overline(m) <= y$. In
  the second case $C(overline(vec(n)), overline(m))$ is provable by @ch06-lem-q-delta0,
  since it is a true $Delta_0$ sentence, and together with $overline(m) <= y$ it
  witnesses $exists z <= y, C(overline(vec(n)), z)$. In the first case Q proves
  $y = overline(0) or dots or y = overline(m)$ by @ch06-lem-q-numerals (iv); for each
  $i <= m$ the sentence $B(overline(vec(n)), overline(i))$ is false and $Delta_0$, so
  $Q tack.r not B(overline(vec(n)), overline(i))$ by @ch06-lem-q-delta0, hence
  $Q tack.r not B(overline(vec(n)), y)$ in this case, which yields the implication
  vacuously. Since the case split holds in Q, so does the universal statement.
]

Positive instances follow directly from @ch06-thm-sigma1-complete, whereas
negative instances use @ch06-lem-q-compare and @ch06-lem-q-numerals (iv) to
discharge a universal statement without induction (MLC Theorem 12.1.9).

Representing *functions* requires slightly more care than representing their
graphs: Q must not only prove that $overline(f(vec(n)))$ satisfies the graph
formula, it must also prove that no *other* $y$ can satisfy it.

#definition("Representable function")[
  A $k$-ary function $f$ on $NN$ is _representable in $T$_ if there is a formula
  $A(x_0, dots, x_(k-1), y)$ characterizing $f(vec(n))$ uniquely in $T$ for
  every numeral tuple $vec(n)$:
  $
    exists A(x_0, dots, x_(k-1), y), forall vec(n) in NN^k, quad
    T tack.r forall y, (A(overline(vec(n)), y) <-> y = overline(f(vec(n)))).
  $
  Equivalently, for each $vec(n) in NN^k$, $T$ proves
  $A(overline(vec(n)), overline(f(vec(n))))$ and
  $
    T tack.r forall y, (A(overline(vec(n)), y) -> y = overline(f(vec(n)))).
  $
] <ch06-def-representable-function>

#theorem("Every computable function is representable in Q")[
  If $f$ is computable then $f$ is representable in $Q$.
] <ch06-thm-function-representable>

*Proof strategy.* First represent the graph of $f$ as a computable relation
$B(vec(x), y)$ via @ch06-thm-computable-representable, then modify it to
"$y$ is the *least* value satisfying $B$" so that uniqueness becomes provable
in Q by splitting $y$ against $overline(f(vec(n)))$ with @ch06-lem-q-compare.

#proof[
  The graph $G_f = {(vec(n), m) | f(vec(n)) = m}$ is a computable relation
  (compute $f(vec(n))$ and compare with $m$), so by
  @ch06-thm-computable-representable there is a formula $B(vec(x), y)$
  representing $G_f$ in Q. Define
  $
    A(vec(x), y) := B(vec(x), y) and forall z <= y, (B(vec(x), z) -> y = z),
  $
  expressing that $y$ is the least witness for the graph. Fix $vec(n)$ and set
  $m = f(vec(n))$.

  First, we show $Q tack.r A(overline(vec(n)), overline(m))$. Because $(vec(n), m) in G_f$,
  representability gives $Q tack.r B(overline(vec(n)), overline(m))$. For the second
  conjunct, work in Q and assume $z <= overline(m)$ and $B(overline(vec(n)), z)$. By
  @ch06-lem-q-numerals (iv), $z = overline(0) or dots or z = overline(m)$. For every
  $i < m$, $(vec(n), i) in.not G_f$, so $Q tack.r not B(overline(vec(n)), overline(i))$,
  eliminating all cases $i < m$ and leaving $z = overline(m)$, hence $overline(m) = z$.

  Conversely, work in Q and assume $A(overline(vec(n)), y)$. By @ch06-lem-q-compare,
  either $y <= overline(m)$ or $overline(m) <= y$. If $overline(m) <= y$, instantiating the
  universal conjunct of $A(overline(vec(n)), y)$ at $z = overline(m)$ and using
  $Q tack.r B(overline(vec(n)), overline(m))$ yields $y = overline(m)$. If $y <= overline(m)$,
  @ch06-lem-q-numerals (iv) gives $y = overline(0) or dots or y = overline(m)$, and
  $Q tack.r not B(overline(vec(n)), overline(i))$ for every $i < m$ rules out all cases
  except $y = overline(m)$. Thus $Q tack.r A(overline(vec(n)), y) <-> y = overline(m)$.
]

#theorem("Graphs and representability")[
  A function $f$ is computable if and only if it is representable in $Q$, if and
  only if its graph is representable in $Q$.
] <ch06-thm-graph-representable>

#reference-note[See MLC #("\u{00A7}")12.1, Theorem 12.1.12. The nontrivial direction is that
a representable graph yields a computable function---by dovetailing proofs in $Q$
to find $m$ with $Q tack.r B(overline(vec(n)), overline(m))$---and a representable function,
which is the construction of @ch06-thm-function-representable.]

Deriving the third Hilbert--Bernays--L#("\u{00F6}")b condition for the second incompleteness
theorem requires @ch06-thm-sigma1-complete to be provable *inside* PRA rather
than merely true in the metalanguage:

#proposition([PRA proves $Sigma_1$-completeness])[
  PRA proves that every true $Sigma_1$ sentence is derivable in Q; more
  precisely, PRA proves the formalized statement "if $A$ is a $Sigma_1$ sentence
  and $A$ is true, then $Q tack.r A$".
] <ch06-prop-pra-sigma1>

#reference-note[See MLC #("\u{00A7}")12.1, Proposition 12.1.13. The proof formalizes the
argument of @ch06-thm-sigma1-complete: PRA can carry out the induction on the
$Delta_0$ matrix because the witnesses are bounded, and it can verify the
numeral computations of @ch06-lem-q-numerals.]

== G#("\u{00F6}")del Numbering

Encoding syntax as natural numbers lets $L_A$-formulas express syntactic
relations; requiring the coding operations to be primitive recursive and
PRA-provable ensures they are representable in Q and satisfy the derivability
conditions.

#definition("G\u{00F6}del numbering")[
  A _G#("\u{00F6}")del numbering_ of a language is an injective map $s |-> overline(s)$ from
  syntactic objects (terms, formulas, finite sequences of formulas) to natural
  numbers such that the set of codes of terms and of formulas, the length of a
  sequence, the $i$-th entry of a sequence, substitution of a term for a free
  variable, negation, and the extraction of the immediate subformulas are all
  primitive recursive functions of the codes, and the basic syntactic identities
  are provable in PRA.
] <ch06-def-godel-numbering>

#remark("How the coding is built")[
  The construction has three layers. First, code the alphabet by numbers; second,
  code finite sequences by iterated pairing, so that the code of a formula
  records its syntax tree; third, verify that the decoding functions and the
  syntactic operations are primitive recursive, which is where the closure
  properties and sequence coding of @ch05 are used. MLC #("\u{00A7}")10.5, Theorem 10.5.1
  gives the payoff: the evaluation function for terms is primitive recursive, the
  satisfaction relation for $Delta_0$ formulas is primitive recursive, and PRA
  proves that both satisfy their recursive specifications.
]

To see how a single integer can encode and uniquely decode an entire syntax
tree by elementary arithmetic, let us compute a concrete example on a miniature
formula language.

#example("A concrete toy G\u{00F6}del numbering computation")[
  Consider formulas generated by atoms $p_n$, negation $not phi$, and
  implication $phi -> psi$. Fix Cantor's explicit pairing bijection
  $ pi(a, b) = (a + b)(a + b + 1) slash 2 + b, $
  and encode syntax trees recursively by tagging constructors modulo $4$:
  $
    "code"(p_n) &= 2 n, \
    "code"(not phi) &= 4 dot "code"(phi) + 1, \
    "code"(phi -> psi) &= 4 dot pi("code"(phi), "code"(psi)) + 3.
  $
  Compute the G#("\u{00F6}")del number of $chi := not (p_0 -> p_1)$ step by step:
  - $"code"(p_0) = 2 dot 0 = 0$ and $"code"(p_1) = 2 dot 1 = 2$;
  - $pi(0, 2) = (0 + 2)(0 + 2 + 1) slash 2 + 2 = 3 + 2 = 5$;
  - $"code"(p_0 -> p_1) = 4 dot 5 + 3 = 23$;
  - $"code"(not (p_0 -> p_1)) = 4 dot 23 + 1 = 93$.
  Conversely, given the integer $93$, a primitive recursive decoder tests $93 mod 4 = 1$,
  recognizes negation with subcode $(93 - 1)/4 = 23$, tests $23 mod 4 = 3$,
  recognizes implication with pair code $(23 - 3)/4 = 5$, inverts $pi$ to
  recover $(0, 2)$, and tests residues $0 mod 2 = 0$ and $2 mod 2 = 0$ to reconstruct
  $not (p_0 -> p_1)$ uniquely.
] <ch06-ex-godel-toy>

The Lean snippet below checks this exact constructor-tagging scheme for the
inductive type `Form`, using mathlib's `Nat.pair` in place of $pi$. Notice
that `code_injective` establishes injectivity directly by structural induction
and arithmetic modulo $4$, while the full primitive-recursive decoding and PRA
verification of syntactic operations for arbitrary first-order languages are
developed in MLC #("\u{00A7}")10.5 and #("\u{00A7}")12.2.

#lean-source("/lean/LogicAndComputation/Arithmetic.lean", "ch06-godel-code")
#lean-snippet("/lean/LogicAndComputation/Arithmetic.lean", "ch06-godel-code")

The proof of injectivity is a case analysis on the two outermost constructors;
the tags make the cases distinguishable because $2n$, $4k+1$ and
$4 dot "pair"(a, b) + 3$ have different residues modulo $4$, and the pairing
function is injective. This is a genuine special case of
@ch06-def-godel-numbering for a toy language --- not a formalization of the general
construction, which quantifies over arbitrary languages and requires the
syntactic operations to be primitive recursive.

== Certified Provability and the Diagonal Lemma

Fix a computably axiomatized theory $T$ extending Q, and choose a c.e. axiom set
$Gamma_T$ that axiomatizes it. Before building self-referential sentences, we
must represent "is a proof in $T$" inside arithmetic as a *decidable* (indeed
primitive recursive) relation.

#definition("Certified proof predicate")[
  Fix a stage-by-stage enumeration $a_s$ of $Gamma_T$. A proof code $p$ includes,
  for every nonlogical-axiom occurrence $A$ in its derivation, a stage $s$ and a
  finite computation trace witnessing that $a_s = A$. The relation
  $"Prf"^*_T (p, y)$ holds when $p$ certifies a correct derivation from $Gamma_T$
  of the sentence coded by $y$. Checking the finite derivation and every finite
  trace is decidable; with the enumerator's traces coded in $p$, this relation is
  primitive recursive. In particular,
  $
    T tack.r A <=> exists p, "Prf"^*_T (p, overline(A)).
  $
] <ch06-def-proof-certificates>

#remark("Raw proof checking is only c.e.")[
  Without certificates, checking a cited axiom may require waiting for it to
  appear in the c.e. enumeration, so the raw proof relation is only c.e. in
  general, not decidable. If the axiom set is decidable (in particular, primitive
  recursive), its citations can be checked directly and the certificates may be
  taken to be trivial.
] <ch06-rem-raw-proof-checking>

#definition("Provability predicate")[
  Let $T$ be a computably axiomatized theory extending Q. Choose a formula
  $"Prf"^*_T (p, y)$ representing the certified decidable relation just defined,
  and define
  $"Prov"_T (y) := exists p, "Prf"^*_T (p, y)$ and
  $"Con"_T := not "Prov"_T (overline(bot))$. We write $overline(A)$ for the numeral
  denoting the code of $A$, so that $"Prov"_T (overline(A))$ is the sentence of $L_A$
  expressing "$A$ is provable in $T$".
] <ch06-def-provability-predicate>

#example("Why certificates turn an existential search into a finite check")[
  Suppose $Gamma_T$ is generated by a Turing machine that outputs axiom $A$ only
  at stage $s = 1000$. Given a bare derivation ending in $B$ that uses $A$,
  verifying that $A in Gamma_T$ by searching the enumeration would require an
  unbounded wait without a supplied stage. For a general c.e. axiom set this
  search need not terminate on negative instances. Packaging the pair
  $(s, "trace")$ inside $p$ lets $"Prf"^*_T (p, overline(B))$ check the trace of
  stage $s = 1000$ and the derivation of $B$ in bounded time.
] <ch06-ex-proof-cert>

Because the certified proof relation is computable, it is representable in Q by
@ch06-thm-computable-representable. Every theorem $T tack.r A$ has a certified
proof code $n$, so representability gives $Q tack.r "Prf"^*_T (overline(n), overline(A))$
and hence $T tack.r "Prov"_T (overline(A))$. Unprovable sentences need not satisfy
$T tack.r not "Prov"_T (overline(A))$, because $T$ may fail to prove the universal
statement $forall p, not "Prf"^*_T (p, overline(A))$ even though it refutes every
numeral instance $not "Prf"^*_T (overline(n), overline(A))$.

Next, how can a sentence $A$ of $L_A$ talk about *its own* G#("\u{00F6}")del number $overline(A)$
when $L_A$ has no self-referential pronoun? We achieve self-reference indirectly
by representing the diagonal substitution function $"diag"$ inside Q. Let us
trace the mechanism with concrete placeholder codes before stating the lemma.

#example("Toy computation of the diagonal construction")[
  Suppose we want a sentence $A$ equivalent in Q to $B(overline(A))$ for a fixed
  one-variable formula $B(x)$---for example, $B(x) := not "Prov"_T (x)$. Define
  $"diag"(n)$ to take the code $n$ of a one-variable formula $C(x)$ and return
  the code of $C(overline(n))$, i.e., $C$ with its free variable replaced by the
  numeral for its *own* code. Since $"diag"$ is computable, Q represents it by
  some formula $C_"diag"(x, y)$ satisfying
  $Q tack.r C_"diag"(overline(n), y) <-> y = overline("diag"(n))$.

  Now form the template $D(x) := exists y, (C_"diag"(x, y) and B(y))$, and
  inspect its G#("\u{00F6}")del code---say, for concrete illustration, $"code"(D) = 41$, and
  suppose substituting $overline(41)$ into $D(x)$ yields a sentence $A := D(overline(41))$
  with $"code"(A) = "diag"(41) = 805$. Note there is no circularity: $D(x)$ is
  written first, its numerical code $41$ is computed afterward, and $A$ simply
  mentions the numeral $overline(41)$. Inside Q, we calculate:
  $
    A = D(overline(41))
    &<-> exists y, (C_"diag"(overline(41), y) and B(y)) \
    &<-> exists y, (y = overline(805) and B(y)) \
    &<-> B(overline(805)) = B(overline(A)).
  $
  So $A$ asserts "$B$ holds of $805$"---which happens to be $A$'s own G#("\u{00F6}")del code.
] <ch06-ex-diagonal-toy>

#lemma("The diagonal lemma")[
  Let $B(x)$ be a formula of $L_A$ with at most the free variable $x$. Then there
  is a sentence $A$ with $Q tack.r A <-> B(overline(A))$.
] <ch06-lem-diagonal>

*Proof strategy.* Represent the computable diagonal substitution map $"diag"$
inside Q by a formula $C_"diag"(x, y)$ using @ch06-thm-function-representable.
Define $D(x) := exists y, (C_"diag"(x, y) and B(y))$ with G#("\u{00F6}")del code $d$, and
substitute $overline(d)$ into $D$ itself to obtain $A := D(overline(d))$ asserting $B(overline(A))$.

#proof[
  Let $"diag"$ be the function which, given the code of a formula $C(x)$ with one
  free variable, returns the code of $C(overline(C))$, the result of substituting the
  numeral for the code of $C$ into $C$ itself (and $0$ if the input does not
  code such a formula). The function is computable --- it is built from
  numeral formation and substitution, which by @ch06-def-godel-numbering are
  primitive recursive on codes --- so by @ch06-thm-function-representable it is
  representable in Q: there is a formula $C_"diag"(x, y)$ with
  $ Q tack.r C_"diag"(overline(n), y) <-> y = overline("diag"(n)) $
  for every $n$.

  Define $D(x) := exists y, (C_"diag"(x, y) and B(y))$, let $d$ be the code of
  $D(x)$, and put $A := D(overline(d))$, so that, by the definition of $"diag"$, the
  code of $A$ is $"diag"(d)$. Applying representability at the argument $d$ gives
  $Q tack.r C_"diag"(overline(d), y) <-> y = overline(A)$. Therefore, working in Q,
  $
    A &= D(overline(d)) \
      &= exists y, (C_"diag"(overline(d), y) and B(y)),
  $
  and substituting the displayed equivalence inside the existential yields
  $A <-> exists y, (y = overline(A) and B(y))$, which in turn is equivalent to
  $B(overline(A))$ because $y = overline(A)$ determines $y$ uniquely. Hence
  $ Q tack.r A <-> B(overline(A)) . $
]

@ch06-lem-diagonal (MLC Theorem 12.3.1) constructs $A$ purely by numeral
substitution into $D(x)$, without any self-referential primitive in $L_A$.
Because the equivalence is proved already in Q, it holds in every theory
extending or interpreting Q without requiring induction.

== The First Incompleteness Theorem

Applying @ch06-lem-diagonal to $not "Prov"_T (x)$ yields a sentence $G$
asserting its own unprovability in $T$. Consistency immediately prevents $T$
from proving $G$. Yet preventing $T$ from proving $not G$ requires more than bare
consistency: an inconsistent theory is ruled out, but a *consistent* theory
could still prove $not G$---i.e. $exists p, "Prf"^*_T (p, overline(G))$---while
simultaneously refuting every standard numeral instance
$not "Prf"^*_T (overline(n), overline(G))$ (witnessed only by a nonstandard "proof"
element, just as in @ch06-ex-nonstandard).

#definition("$omega$-consistency")[
  A theory $T$ in a language containing $0$ and $"succ"$ is _$omega$-consistent_ if
  there is no formula $A(x)$ such that $T$ proves $exists x, A(x)$ while
  refuting every numeral instance $A(overline(n))$:
  $
    not exists A(x), ((T tack.r exists x, A(x)) and forall n in NN, (T tack.r not A(overline(n)))).
  $
] <ch06-def-omega-consistent>

Every $omega$-consistent theory is consistent, since an inconsistent theory proves
both $exists x, A(x)$ and $not A(overline(n))$ for all $n$. The converse fails: if $G$
is the G#("\u{00F6}")del sentence for PA below, then $"PA" union {not G}$ is consistent (by
the first branch of @ch06-thm-godel1 and @ch06-prop-independence), yet it
proves $exists p, "Prf"^*_"PA" (p, overline(G))$ while refuting
$"Prf"^*_"PA" (overline(n), overline(G))$ for every $n in NN$, making it consistent yet
$omega$-inconsistent!

#theorem("First incompleteness theorem, two branches")[
  Let $T$ be a computably axiomatized theory extending Q and let $"Prov"_T$ be a
  provability predicate for $T$. Let $G$ be a sentence with
  $T tack.r G <-> not "Prov"_T (overline(G))$, obtained from @ch06-lem-diagonal.
  Then:
  + if $T$ is consistent, then $T tack.r.not G$;
  + if $T$ is $omega$-consistent, then $T tack.r.not not G$.
] <ch06-thm-godel1>

*Proof strategy.* If $T tack.r G$, a certified proof code $d$ exists, so
representability forces $T tack.r "Prov"_T (overline(G))$, contradicting
$G <-> not "Prov"_T (overline(G))$. If $T tack.r not G$, then $T$ proves the
existential $exists p, "Prf"^*_T (p, overline(G))$ even though consistency forbids
any standard proof code $n$ of $G$, violating $omega$-consistency.

#proof[
  For the first claim, suppose toward a contradiction that $T tack.r G$. Then
  there is a proof of $G$ in $T$, with some code $d$. Since $"Prf"^*_T$ represents
  the proof relation, $Q tack.r "Prf"^*_T (overline(d), overline(G))$, and hence
  $T tack.r "Prov"_T (overline(G))$ by existential introduction. But the fixed-point
  property gives $T tack.r G <-> not "Prov"_T (overline(G))$, so
  $T tack.r not "Prov"_T (overline(G))$ as well, and $T$ is inconsistent.

  For the second claim, suppose that $T tack.r not G$, hence
  $T tack.r exists x, "Prf"^*_T (x, overline(G))$ by the fixed-point property. If $T$ is
  inconsistent we are done, since an inconsistent theory is $omega$-inconsistent; so
  assume $T$ is consistent. Then $T$ does not prove $G$, by the first claim. For
  each $n$ the sentence $"Prf"^*_T (overline(n), overline(G))$ is false, because $n$ codes a
  proof of $G$ only if $G$ is provable in $T$. Representability of the proof
  relation therefore gives $Q tack.r not "Prf"^*_T (overline(n), overline(G))$ for every
  $n$, and hence the same in $T$. Thus $T$ proves an existential while refuting all
  its instances, which is $omega$-inconsistency.
]

#example("What the G\u{00F6}del sentence says")[
  The sentence $G$ satisfies $T tack.r G <-> not "Prov"_T (overline(G))$, so it
  asserts its own unprovability. For the fixed point constructed in Q,
  consistency of $T$ already makes $G$ true in $NN$: the first branch of
  @ch06-thm-godel1 rules out any certified standard proof of $G$, so
  $"Prov"_T (overline(G))$ is false in $NN$, where the Q-provable biconditional
  holds. This does not show that $T$ cannot prove $not G$. A consistent but
  unsound $T$ can prove that false sentence; $omega$-consistency rules out
  this possibility by the second branch of @ch06-thm-godel1.
] <ch06-ex-godel-sentence>

Can we drop $omega$-consistency altogether and still obtain an independent
sentence assuming *only* consistency? Yes---either via computability theory
(no consistent, computably axiomatized extension of Q is decidable, whereas
every complete computably axiomatized theory is decidable), or explicitly by
Rosser's trick.

#theorem("Incompleteness, sharp form")[
  There is no theory $T$ that is simultaneously complete, consistent, computably
  axiomatized, and extending Q.
] <ch06-thm-godel1-sharp>

#reference-note[See MLC #("\u{00A7}")12.2, Theorem 12.2.6, whose computability proof uses
Lemma 12.2.4 (every consistent theory extending Q is undecidable) and
Proposition 12.2.5 (every complete computably axiomatized theory is decidable).
Alternatively, @ch06-thm-rosser immediately below exhibits an explicit
independent sentence using consistency alone.]

Rosser's modification replaces "there is no proof of me" with "for every proof
of me, there is a smaller or equal proof of my negation." Because searching below
a concrete numeral $overline(p)$ is bounded, Q settles the comparison cleanly using
@ch06-lem-q-numerals (iv) and @ch06-lem-q-compare.

#theorem("Rosser's incompleteness theorem")[
  Let $T$ be a consistent computably axiomatized theory extending Q. There is a
  sentence $R$ such that
  $
    Q tack.r R <-> forall p, ("Prf"^*_T (p, overline(R)) ->
      exists q <= p, "Prf"^*_T (q, overline(not R))).
  $
  The theory $T$ proves neither $R$ nor $not R$.
] <ch06-thm-rosser>

*Proof strategy.* Let $"neg"(x)$ be a formula representing syntactic negation
in Q, and apply the diagonal lemma (@ch06-lem-diagonal) to
$
  B(x) := forall p, ("Prf"^*_T (p, x) -> exists q <= p, exists z, ("neg"(x, z) and "Prf"^*_T (q, z)))
$
to obtain $R$. If $T tack.r R$ with proof code $p$, instantiating $R$ at
$overline(p)$ yields $T tack.r exists q <= overline(p), "Prf"^*_T (q, overline(not R))$
(a bounded search over the proof code $q$); meanwhile consistency gives
$T tack.r.not not R$, so Q refutes each of the finitely many standard proof
codes $q = overline(0), dots, overline(p)$ and unfolds $q <= overline(p)$ via
@ch06-lem-q-numerals (iv) to refute that bounded existential in $T$,
contradicting consistency without assuming soundness. If $T tack.r not R$ with
code $q$, then splitting arbitrary $p$ against $overline(q)$ via
@ch06-lem-q-compare yields $T tack.r R$.

#proof[
  Since syntactic negation is primitive recursive (@ch06-def-godel-numbering),
  @ch06-thm-function-representable provides a formula $"neg"(x, z)$ representing
  it in Q: $Q tack.r "neg"(overline(A), z) <-> z = overline(not A)$ for every sentence $A$.
  Applying @ch06-lem-diagonal to
  $
    B(x) := forall p, ("Prf"^*_T (p, x) -> exists q <= p, exists z, ("neg"(x, z) and "Prf"^*_T (q, z)))
  $
  yields a sentence $R$ with $Q tack.r R <-> B(overline(R))$. Since
  $Q tack.r "neg"(overline(R), z) <-> z = overline(not R)$, substituting into $B(overline(R))$ gives
  $
    Q tack.r R <-> forall p, ("Prf"^*_T (p, overline(R)) -> exists q <= p, "Prf"^*_T (q, overline(not R))).
  $

  Suppose first that $T tack.r R$, and let $p in NN$ be a certified proof code
  of $R$ in $T$. By representability, $Q tack.r "Prf"^*_T (overline(p), overline(R))$.
  Since $T$ extends Q and $T tack.r R$, instantiating the universal quantifier
  in $R$ at $p = overline(p)$ yields $T tack.r exists q <= overline(p), "Prf"^*_T (q, overline(not R))$.
  However, because $T$ is consistent and $T tack.r R$, we have $T tack.r.not not R$,
  so for every $j <= p$ the relation $"Prf"^*_T (j, overline(not R))$ is false;
  by representability, $Q tack.r not "Prf"^*_T (overline(j), overline(not R))$ for
  each $j <= p$. By @ch06-lem-q-numerals (iv),
  $
    Q tack.r q <= overline(p) -> (q = overline(0) or dots or q = overline(p)),
  $
  so
  $
    Q tack.r not exists q <= overline(p), "Prf"^*_T (q, overline(not R)),
  $
  contradicting consistency of $T$ (since $T$ extends Q). Thus $T tack.r.not R$.

  Suppose second that $T tack.r not R$, and let $q in NN$ be a certified proof
  code of $not R$ in $T$. By representability, $Q tack.r "Prf"^*_T (overline(q), overline(not R))$.
  Since $T tack.r.not R$ (established above), for every $i < q$ the relation
  $"Prf"^*_T (i, overline(R))$ is false, so $Q tack.r not "Prf"^*_T (overline(i), overline(R))$.
  Now work in $T$ and let $p$ be arbitrary; assume $"Prf"^*_T (p, overline(R))$. By
  @ch06-lem-q-compare, either $p <= overline(q)$ or $overline(q) <= p$. If $overline(q) <= p$,
  then $q = overline(q)$ witnesses $exists q' <= p, "Prf"^*_T (q', overline(not R))$. If
  $p <= overline(q)$, @ch06-lem-q-numerals (iv) gives $p = overline(0) or dots or p = overline(q)$;
  every case $p = overline(i)$ with $i < q$ contradicts $not "Prf"^*_T (overline(i), overline(R))$,
  leaving only $p = overline(q)$, in which case $q' = overline(q)$ satisfies $q' <= p$ and
  $"Prf"^*_T (q', overline(not R))$. Hence $T$ proves
  $
    forall p, ("Prf"^*_T (p, overline(R)) -> exists q' <= p, "Prf"^*_T (q', overline(not R))),
  $
  so $T tack.r R$ by the fixed-point equivalence, contradicting consistency of $T$.
  Thus $T tack.r.not not R$ as well.
]

The same diagonal lemma also explains why *truth* in $NN$ cannot be defined by
  any single $L_A$-formula, even though provability in $T$ is definable by a
  $Sigma_1$ formula obtained by choosing the $Sigma_1$ representative in
  @ch06-thm-computable-representable.

#proposition("Tarski's theorem")[
  There is no formula $"Tr"(x)$ of $L_A$ such that for every sentence $A$,
  $ NN models "Tr"(overline(A)) <-> A. $
] <ch06-prop-tarski>

#proof[
  Suppose toward a contradiction that $"Tr"(x)$ had that property. Apply
  @ch06-lem-diagonal to $B(x) := not "Tr"(x)$, obtaining a sentence $A$ with
  $Q tack.r A <-> not "Tr"(overline(A))$. Since $Q subset.eq "Th"(NN)$, this
  equivalence holds in $NN$, so $NN models A <-> not "Tr"(overline(A))$. On the
  other hand, the assumed property of $"Tr"$ at the sentence $A$ gives
  $NN models "Tr"(overline(A)) <-> A$. Together they imply $NN models A <-> not A$,
  a contradiction.
]

#reference-note[See MLC #("\u{00A7}")10.5, Theorem 10.5.2, which proves more: the truth
predicate for $Sigma_n$ sentences is $Sigma_n$ but not $Pi_n$ for each $n$, so
the arithmetic hierarchy does not collapse, and the full truth predicate is not
arithmetically definable. @ch06-prop-tarski is the special case for the full
language.]

== The Second Incompleteness Theorem and L#("\u{00F6}")b's Theorem

Whereas @ch06-thm-godel1 uses representability only externally to deduce
$T tack.r.not G$, the second incompleteness theorem formalizes that deduction
inside $T$ as $T tack.r "Con"_T -> G$. This internal proof requires
$"Prov"_T$ to satisfy three structural provability conditions rather than
merely representing proofs pointwise.

#definition("Hilbert\u{2013}Bernays\u{2013}L\u{00F6}b conditions")[
  A formula $"Prov"_T (y)$ satisfies the _Hilbert--Bernays--L#("\u{00F6}")b derivability
  conditions_ if, for all sentences $A, B$:
  + $ T tack.r A ==> T tack.r "Prov"_T (overline(A)) $;
  + $ T tack.r "Prov"_T (overline(A -> B)) -> ("Prov"_T (overline(A)) -> "Prov"_T (overline(B))); $
  + $ T tack.r "Prov"_T (overline(A)) -> "Prov"_T (overline("Prov"_T (overline(A)))). $
] <ch06-def-hbl>

Condition 1 is a closure property of the theory, condition 2 says that $T$ can
simulate modus ponens at the level of codes, and condition 3 says that $T$ can
verify, of a given sentence, that the provability of that sentence is itself
provable (formalized $Sigma_1$-completeness, @ch06-prop-pra-sigma1). MLC #("\u{00A7}")12.4
  explains why all three hold for a standard arithmetization of certified
  provability when $T$ contains the requisite PRA reasoning (in particular,
  for PA). This requires a provability formula built from proof operations
  verified in PRA, not an arbitrary numeralwise representative of the same
  relation: concatenation, transformation, and copying of proofs must carry
  their finite enumeration traces along in the formalized reasoning.

#example("Why conditions 1\u{2013}3 cannot be omitted")[
  Suppose $T$ is consistent and define an artificial "provability" formula
  $ "Prov"'_T (y) := "Prov"_T (y) and y != overline(bot). $
  It still satisfies condition 1: $T$ has no proof of $bot$, and for each
  other sentence $A$, $T$ proves $overline(A) != overline(bot)$. In $NN$
  the two predicates agree at every numeral, including $overline(bot)$.
  Yet its corresponding consistency sentence
  $"Con"'_T := not "Prov"'_T (overline(bot))$ reduces to
  $not ("Prov"_T (overline(bot)) and overline(bot) != overline(bot))$, which is a tautology
  provable in $T$! What breaks is condition 2 (modus ponens from $A$ and
  $A -> bot$ collapses if $bot$ is manually excluded from $"Prov"'_T$).
  Thus numeralwise representability alone does not ensure condition 2.
] <ch06-ex-hbl-counterexample>

#theorem("Second incompleteness theorem")[
  Let $T$ be a computably axiomatized theory interpreting Q, let $"Prov"_T$
  satisfy conditions 1--3 of @ch06-def-hbl, and let $"Con"_T$ be
  $not "Prov"_T (overline(bot))$. If $T$ is consistent then $T tack.r.not "Con"_T$.
] <ch06-thm-godel2>

*Proof strategy.* Formalize the first half of G#("\u{00F6}")del's first incompleteness
theorem inside $T$ itself---proving $T tack.r "Con"_T -> G$ from conditions 1--3
by chaining coded modus ponens with condition 3---and then derive a
contradiction if $T$ proved $"Con"_T$.

#proof[
  Let $G$ be the G#("\u{00F6}")del sentence for $"Prov"_T$, so that
  $T tack.r G <-> not "Prov"_T (overline(G))$, and reason in $T$.

  From $T tack.r G -> not "Prov"_T (overline(G))$, condition 1 gives
  $T tack.r "Prov"_T (overline(G -> not "Prov"_T (overline(G))))$, and condition 2 then
  gives
  $
    T tack.r "Prov"_T (overline(G)) -> "Prov"_T (overline(not "Prov"_T (overline(G)))).
  $
  Next, the following propositional tautology is provable in $T$:
  $
    T tack.r not "Prov"_T (overline(G)) -> ("Prov"_T (overline(G)) -> bot).
  $
  So by conditions 1 and 2,
  $
    T tack.r "Prov"_T (overline(not "Prov"_T (overline(G))))
    -> "Prov"_T (overline("Prov"_T (overline(G)) -> bot)).
  $
  Condition 2 applied to $overline("Prov"_T (overline(G)) -> bot)$ gives
  $
    T tack.r "Prov"_T (overline("Prov"_T (overline(G)) -> bot))
    -> ("Prov"_T (overline("Prov"_T (overline(G)))) -> "Prov"_T (overline(bot))).
  $
  Chaining the three displayed implications,
  $
    T tack.r "Prov"_T (overline(G))
    -> ("Prov"_T (overline("Prov"_T (overline(G)))) -> "Prov"_T (overline(bot))).
  $
  Condition 3 gives
  $
    T tack.r "Prov"_T (overline(G)) -> "Prov"_T (overline("Prov"_T (overline(G)))),
  $
  so $T tack.r "Prov"_T (overline(G)) -> "Prov"_T (overline(bot))$; by contraposition,
  $
    T tack.r not "Prov"_T (overline(bot)) -> not "Prov"_T (overline(G)),
  $
  which is $T tack.r "Con"_T -> G$ after unfolding the definitions.

  Now suppose $T$ were consistent and $T tack.r "Con"_T$. Then $T tack.r G$, so
  $T tack.r "Prov"_T (overline(G))$ by condition 1, and since
  $T tack.r G <-> not "Prov"_T (overline(G))$, the theory $T$ proves both a sentence
  and its negation, contradicting consistency. Hence
  $ T tack.r.not "Con"_T . $
]

#remark("What the second theorem does not say")[
  $"Con"_T$ is a sentence only after a provability predicate has been chosen, and
  different predicates satisfying the conditions can give inequivalent
  consistency sentences --- this is the "intensionality" of the second theorem, and
  it is why the Hilbert--Bernays--L#("\u{00F6}")b conditions belong to the statement rather
  than to the proof. MLC #("\u{00A7}")12.4 also notes the asymmetric converse: a consistent
  theory can prove $not "Con"_T$ (its own inconsistency), provided it is unsound.
  Consistency alone already rules out $T tack.r "Con"_T$, whereas soundness is
  what rules out $T tack.r not "Con"_T$.
]

A striking generalization of @ch06-thm-godel2 asks which sentences $A$ satisfy
the reflection principle $T tack.r "Prov"_T (overline(A)) -> A$ ("if $A$ is provable
in $T$, then $A$ holds"). L#("\u{00F6}")b's theorem shows that $T$ can never assert its own
soundness for $A$ unless $T$ already proves $A$ outright.

#theorem("L\u{00F6}b's theorem")[
  Let $T$ be a theory interpreting Q and let $"Prov"_T$ satisfy conditions 1--3.
  If $T tack.r "Prov"_T (overline(A)) -> A$, then $T tack.r A$.
] <ch06-thm-lob>

*Proof strategy.* Build a diagonal sentence $B$ asserting that its own
provability implies $A$, show $T tack.r "Prov"_T (overline(B)) -> "Prov"_T (overline(A))$
via conditions 1--3, and combine this with the hypothesis on $A$ to derive $B$
and hence $A$.

#proof[
  By @ch06-lem-diagonal applied to $C(x) := "Prov"_T (x) -> A$, there is a
  sentence $B$ with $T tack.r B <-> ("Prov"_T (overline(B)) -> A)$. From this
  biconditional, conditions 1 and 2 give
  $
    T tack.r "Prov"_T (overline(B))
    -> "Prov"_T (overline("Prov"_T (overline(B)) -> A)).
  $
  Applying condition 2 to $overline("Prov"_T (overline(B)) -> A)$ yields
  $
    T tack.r "Prov"_T (overline("Prov"_T (overline(B)) -> A))
    -> ("Prov"_T (overline("Prov"_T (overline(B))))
      -> "Prov"_T (overline(A))),
  $
  and condition 3 gives
  $
    T tack.r "Prov"_T (overline(B)) -> "Prov"_T (overline("Prov"_T (overline(B)))).
  $
  Chaining, $T tack.r "Prov"_T (overline(B)) -> "Prov"_T (overline(A))$. The hypothesis
  $T tack.r "Prov"_T (overline(A)) -> A$ then gives
  $T tack.r "Prov"_T (overline(B)) -> A$, which by the fixed-point property gives
  $T tack.r B$. Condition 1 then gives $T tack.r "Prov"_T (overline(B))$, and
  applying the implication just established yields $T tack.r A$.
]

L#("\u{00F6}")b's theorem is the "Santa Claus" argument of MLC #("\u{00A7}")12.4 made rigorous: an
argument establishing "if this sentence is true then Santa Claus exists" cannot be
allowed to conclude that Santa Claus exists, and the fixed-point lemma is the
precise reason it cannot. Its special case $A := bot$ recovers the second
incompleteness theorem, since $T tack.r "Prov"_T (overline(bot)) -> bot$ would give
$T tack.r bot$, contradicting consistency.

== Completeness of Logic versus Incompleteness of Arithmetic

#recall("Completeness and the deduction theorem")[
  By Part I #part-ref(<co8>, [Chapter 8]), $T union {A} tack.r bot$ holds if
  and only if $T tack.r A -> bot$ (deduction theorem, #part-ref(<ch03-thm-deduction>, [Part I Chapter 8])), and
  a first-order theory is consistent if and only if it has at least one model
  (completeness theorem, #part-ref(<ch04-thm-completeness-fo>, [Part I Chapter 8])).
]
First-order completeness (Part I #part-ref(<co8>, [Chapter 8])) and G#("\u{00F6}")del incompleteness
(@ch06-thm-godel1-sharp) apply the word "complete" to two different objects.
Completeness of *first-order logic* states that for any set of premises $T$,
every sentence true in *every* model of $T$ is derivable from $T$.
Incompleteness of an *arithmetical theory* states that no consistent, computably
axiomatized extension $T$ of Q decides every sentence of $L_A$, so no such $T$
generates all sentences true in the single intended structure $NN$.

#proposition("Independence and models")[
  Let $T$ be a consistent theory and $A$ a sentence in its language. If
  $T tack.r.not A$ and $T tack.r.not not A$, then $T union {A}$ and
  $T union {not A}$ are both consistent, and by the completeness theorem both
  have models.
] <ch06-prop-independence>

#proof[
  If $T union {A}$ were inconsistent, then $T union {A} tack.r bot$, so by the
  deduction theorem $T tack.r A -> bot$, that is $T tack.r not A$, contrary to
  the hypothesis. The other case is symmetric. The existence of models is the
  completeness theorem of Part I #part-ref(<co8>, [Chapter 8]) applied to the consistent theories
  $T union {A}$ and $T union {not A}$.
]

  Thus an independent sentence $A$ holds in some models of $T$ and fails in
  others. Independence alone does not imply truth in $NN$; for the canonical
  G#("\u{00F6}")del sentence $G$, truth follows instead from consistency and the
  Q-provable fixed-point equivalence (@ch06-ex-godel-sentence). Both first-order
validity and the theorem set of any consistent, computably axiomatized extension of Q are computably enumerable (by
enumerating finite derivations) yet undecidable: a complete proof search
eventually halts on theorems, but provides no termination bound on non-theorems.

The table below summarizes how each hypothesis of the incompleteness theorems
contributes to the proofs---and what counterexample emerges when any single
hypothesis is dropped.

#table(
  columns: (auto, 1fr, 1fr),
  inset: 6pt,
  align: left,
  table.header([*Hypothesis*], [*Used for*], [*What fails without it*]),
  [Computable axiomatization],
  [Enumerating proofs; conditions 1--3],
  [$"Th"(NN)$ is complete but has no effective axiomatization, so it is not a counterexample],
  [Consistency, first branch],
  [$T tack.r.not G$],
  [An inconsistent theory proves every sentence, including both $G$ and $not G$],
  [$omega$-consistency or $Sigma_1$-soundness, second branch],
  [$T tack.r.not not G$],
  [A consistent theory can prove $not G$ and be $omega$-inconsistent; the Rosser sentence avoids this with a different predicate],
  [Extending or interpreting Q],
  [Representability and $Sigma_1$-completeness],
  [Presburger arithmetic has no multiplication symbol, so it cannot state Q's axioms; a complete decidable theory of an infinite structure is therefore not a counterexample (@cmp-undecidability)],
  [Conditions 1--3, second theorem],
  [Formalizing the first theorem inside $T$],
  [A merely representing predicate need not be provably transparent (@ch06-ex-hbl-counterexample)],
)

Returning to our opening question, the limits of formal arithmetic are now
exact. Because Robinson arithmetic Q is already strong enough to represent all
computable relations and because G#("\u{00F6}")del numbering turns finite syntax into
numbers, any consistent, computably axiomatized theory extending Q can diagonalize
on its own provability predicate and must leave sentences undecidable
(@ch06-thm-godel1-sharp). Moreover, once $T$ can verify the three
Hilbert--Bernays--L#("\u{00F6}")b conditions internally, consistency prevents $T$ from
proving $"Con"_T$ (@ch06-thm-godel2).

#key-idea[Arithmetization turns syntax into numbers and computation into
$Sigma_1$-provability in Q; the diagonal lemma turns predicates of codes into
self-referential sentences. Together they force every consistent, computably
axiomatized extension of Q to be incomplete---and when the theory verifies the
derivability conditions internally, unable to prove its own consistency.]

#remark("Diagonalization as a categorical fixed-point theorem")[
  G#("\u{00F6}")del's diagonal lemma, Tarski's undefinability of truth, Cantor's theorem, and the halting problem share a diagonal construction. #note-ref(<p3-note-lawvere-lambek>, [Part III Extended Note 3]) explains its relationship with Lawvere's fixed-point theorem and why the G#("\u{00F6}")del construction needs a separate representability argument.
]

== Exercises

#exercise("A model of Q refuting a trivial law")[
  Construct a model of Q in which $forall x, ("succ"(x) != x)$ is false. Explain
  why your model must be infinite, and verify the successor, addition and
  multiplication axioms for your structure.
] <ch06-exer-q-model>

#exercise("Closure properties of representability")[
  Fix a theory $T$ extending Q. (a) Show that if $R$ is representable then so is
  its complement. (b) Show that if $R$ and $S$ are representable then so are
  $R inter S$ and $R union S$. (c) Show that if $R$ is representable and
  $f : NN -> NN$ is computable then ${vec(x) | R(f(vec(x)))}$ is representable.
  (d) Explain why (a)--(c) do not immediately show that every computably
  enumerable set is representable.
] <ch06-exer-repr-closure>

#exercise("The diagonal lemma in action")[
  Fix a computably axiomatized $T$ extending Q. (a) Apply the diagonal lemma to
  produce a sentence $A$ with $T tack.r A <-> not "Prov"_T (overline(A))$. (b) Show
  that if $T$ is consistent then $T tack.r.not A$. (c) Explain why the argument
  of (b) does not show $T tack.r.not not A$, and state the extra hypothesis under
  which it would.
] <ch06-exer-diagonal>

#exercise("From consistency to the G\u{00F6}del sentence")[
  Let $T$, $"Prov"_T$ and $G$ be as in @ch06-thm-godel2. Using only conditions
  1--3 of @ch06-def-hbl, prove $T tack.r "Con"_T -> G$. Then explain why this
  alone does not prove $T tack.r "Con"_T$, and why it does prove
  $T tack.r.not "Con"_T$ once $T$ is assumed consistent.
] <ch06-exer-con-implies-g>

#exercise("Criticize the argument")[
  A student argues: "For each $n$, $T$ proves that $n$ does not code a proof of
  $bot$; therefore $T$ proves $forall x, not "Prf"^*_T (x, overline(bot))$; therefore
  $T$ proves $"Con"_T$." Identify the false step, compare it with $omega$-consistency,
  and say which additional hypothesis would make the argument valid.
] <ch06-exer-omega-fallacy>

#exercise("Provability is c.e. but not decidable")[
  Let $"Thm"(T)$ be the set of codes of theorems of a consistent, computably
  axiomatized theory $T$ extending Q. (a) Show that $"Thm"(T)$ is computably enumerable.
  (b) Show, using the undecidability of Q (MLC #("\u{00A7}")12.2, Lemma 12.2.4) or the
  halting problem of @ch05, that $"Thm"(T)$ is not decidable. (c) Explain why
  (a) and (b) together are not a contradiction.
] <ch06-exer-provability-ce>

#exercise("Why Presburger arithmetic is not a counterexample")[
  Presburger arithmetic is consistent, complete, computably axiomatized, and its
  domain is infinite (@cmp-undecidability). Reconcile this with
  @ch06-thm-godel1-sharp by identifying which hypothesis fails, and explain what
  goes wrong if one tries to represent the multiplication function in it.
] <ch06-exer-presburger-contrast>

#exercise("Self-reference and truth")[
  Assume that there is a formula $"Tr"(x)$ of $L_A$ with
  $NN models "Tr"(overline(A)) <-> A$ for every sentence $A$. Derive a contradiction
  using @ch06-lem-diagonal, and explain which requirement of
  @ch06-def-godel-numbering the argument uses.
] <ch06-exer-tarski>

#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, proof, proof-sketch, reference-note, solution, lean-source, prerequisites, recall
#import "/notes/parts/03-logic-computability/lib.typ": reading-guide
#import "/notes/common/lean.typ": lean-snippet

= Undecidability of Validity and Presburger Arithmetic <cmp-undecidability>

Chapter 2 opened with a question left unresolved by Part I #part-ref(<co8>, [Chapter 8]): because first-order logic is complete, enumerating finite derivations semidecides validity, yet leaves non-valid sentences running forever. Now that Chapter 2 has proved the halting problem undecidable (@ch05-thm-halting-undecidable) and Chapter 3 has shown that Robinson arithmetic Q represents all computable relations (@ch06-thm-computable-representable), can we finally settle Hilbert's *Entscheidungsproblem*---deciding whether a given first-order sentence is valid?

A second puzzle pushes in the opposite direction. If arithmetic with addition and multiplication produces undecidability, what happens if we discard multiplication and study arithmetic with addition and order alone over $ZZ$? Does an infinite universe still make first-order truth undecidable, or does removing multiplication strip away the power to encode computations?

#prerequisites[
  - *Formal Part I Core:* First-order structures, satisfaction, validity, satisfiability, the deduction theorem, soundness, and completeness from Part I #part-ref(<co7>, [Chapter 7]) and #part-ref(<co8>, [Chapter 8]) (#part-ref(<ch02-def-fol-semantics>, [first-order semantics]), #part-ref(<ch03-thm-deduction>, [the deduction theorem]), #part-ref(<ch04-thm-soundness-fo>, [soundness]), #part-ref(<ch04-thm-completeness-fo>, [completeness])).
  - *Formal Part III Core:* Finite axiomatization of Robinson arithmetic Q from @ch06 (@ch06-def-q); Kleene normal form, undecidability and c.e.-completeness of $H$, and many-one reductions from @ch05 (@ch05-thm-normal-form, @ch05-thm-halting-undecidable, @ch05-def-many-one, @ch05-prop-reduction, @ch05-thm-halting-complete); and $Sigma_1$-completeness and representability in Q from @ch06-inc (@ch06-thm-sigma1-complete, @ch06-thm-computable-representable).
  - *Informal intuition (for motivation only):* Eliminating variables from systems of linear inequalities over $RR$ and solving simultaneous linear congruences via the Chinese remainder theorem motivate quantifier elimination without entering Core proofs.
]

#reading-guide((
  ("Undecidability and c.e.-completeness of first-order validity", [MLC #("\u{00A7}")12.2], [LAMR #("\u{00A7}")6.1--6.6], [---]),
  ("Decidable fragments of first-order logic", [MLC #("\u{00A7}")4.4, #("\u{00A7}")12.5], [---], [---]),
  ("Presburger arithmetic and quantifier elimination", [MLC #("\u{00A7}")12.5], [LAMR #("\u{00A7}")14.1--14.5], [TPIL #("\u{00A7}")8.3--8.6]),
  ("Decidable versus undecidable theories of infinite structures", [MLC #("\u{00A7}")12.5], [---], [---]),
))

== The Entscheidungsproblem

#recall("Finite axiomatization of Q and Kleene normal form")[
  Robinson arithmetic Q (@ch06-def-q) has finitely many axioms, so their
  conjunction $E$ is a single $L_A$-sentence; by @ch06-thm-sigma1-complete, Q
  proves every true $Sigma_1$ sentence. By @ch05-thm-normal-form,
  $phi_e (x) arrow.b$ holds iff $exists s, T(e, x, s)$ for a primitive
  recursive predicate $T$, and $H = {(e, x) | phi_e (x) arrow.b}$ is
  undecidable and c.e.-complete (@ch05-thm-halting-undecidable,
  @ch05-thm-halting-complete).
]

Hilbert's _Entscheidungsproblem_ asks for an algorithm deciding whether an
arbitrary first-order sentence is valid. Because Robinson arithmetic $Q$ is
finitely axiomatized by a single conjunction $E$, provability of a $Sigma_1$
halting sentence $A_(e,x)$ in $Q$ coincides with validity of $E -> A_(e,x)$,
reducing the halting problem $H$ directly to first-order validity.

#theorem("First-order validity is undecidable")[
  Let $L$ be the language of arithmetic and let $"Val"$ be the set of codes of
  valid $L$-sentences. Then $"Val"$ is not decidable. In fact, for any language
  containing a binary relation symbol, the set of valid sentences is undecidable.
] <ch05-thm-validity-undecidable>

*Proof strategy.* Let $E$ be the conjunction of Q's finitely many axioms, so
that $Q tack.r A$ iff $models E -> A$ by soundness, completeness, and the
deduction theorem. Represent Kleene's primitive recursive predicate $T$ inside
Q so that $A_(e,x) := exists s, theta_(e,x)(s)$ is $Sigma_1$ and true in $NN$
iff $phi_e (x) arrow.b$; then $(e, x) |-> (E -> A_(e,x))$ is a computable
many-one reduction from $H$ to $"Val"$.

#proof[
  Let $Q$ be Robinson arithmetic (@ch06-def-q); the two facts used here are that
  $Q$ is finitely axiomatized and proves every true $Sigma_1$ sentence
  (@ch06-thm-sigma1-complete; MLC #("\u{00A7}")12.1, Theorem 12.1.7).
  Let $E$ be the conjunction of the finitely many axioms of $Q$, so that for
  every sentence $A$,
  $ Q tack.r A quad <=> quad models E -> A. $
  Indeed, the conjunction rules give $Q tack.r A$ iff $E tack.r A$, and
  implication introduction, soundness, and completeness give the latter iff
  $E -> A$ is valid.

  Now reduce $H$ to $"Val"$. By @ch05-thm-normal-form, $phi_e (x) arrow.b$ if and
  only if $exists s, T(e, x, s)$ holds, where $T$ is primitive recursive. Choose
  Choose a single $Sigma_1$ formula $theta(e,x,s)$ representing the primitive
  recursive relation $T$ in Q, using the explicit $Sigma_1$ construction in
  @ch06-thm-computable-representable. Then $A_(e,x) := exists s, theta(overline(e),overline(x),s)$
  has $Sigma_1$ form (combining the initial existential quantifiers), and is
  true in $NN$ exactly when $phi_e (x) arrow.b$.

  If $phi_e (x) arrow.b$ then $A_(e,x)$ is a true $Sigma_1$ sentence, so
  $Q tack.r A_(e,x)$ and hence $models E -> A_(e,x)$. If $phi_e (x) arrow.t$ then
  $A_(e,x)$ is false in the standard model $NN$; since $NN$ satisfies $E$, the
  sentence $E -> A_(e,x)$ is false in $NN$ and therefore not valid. Thus
  $(e, x) |-> (E -> A_(e,x))$ is a many-one reduction of $H$ to $"Val"$. The
  map is computable, since $E$ is fixed and $A_(e,x)$ is obtained by
  substituting numerals for $e$ and $x$ into a fixed formula. Undecidability of
  $"Val"$ follows from @ch05-prop-reduction.

  The last claim follows because the theory of a structure with one binary
  relation can interpret arithmetic; MLC #("\u{00A7}")12.2, Corollary 12.2.13 makes this
  precise.
]

#example("Why finite axiomatizability of Q is crucial in the reduction")[
  Suppose we tried to replace Q with Peano arithmetic PA in the proof of
  @ch05-thm-validity-undecidable. Because PA's induction schema consists of
  infinitely many axioms, there is no single conjunction $E_"PA"$ capturing all
  of PA inside one first-order implication $E -> A_(e,x)$. By contrast, Q's
  six axiom groups form one finite conjunction $E$. When $(e, x) in H$ halts in
  five steps, that finite halting computation history is encoded by a concrete
  natural number $s_0 in NN$ (in general far larger than $5$); then
  $T(e, x, s_0)$ holds, so Q proves $theta_(e,x) (overline(s_0))$ and
  $A_(e,x)$ is witnessed already by the standard numeral $overline(s_0)$. Hence
  *every* model of $E$---even nonstandard models like #ref(<ch06-ex-q-model>)---must
  validate $A_(e,x)$, making $E -> A_(e,x)$ valid; when $(e, x) in.not H$, the
  standard model $NN$ satisfies $E$ and falsifies $A_(e,x)$, witnessing
  invalidity.
] <ch05-ex-validity-reduction>

#theorem("Validity is c.e.-complete")[
  Let $"Val"_A$ be the set of codes of valid $L_A$-sentences, and $"Sat"_A$ the
  set of codes of satisfiable $L_A$-sentences. Then $"Val"_A$ is c.e.-complete
  under many-one reducibility, and $"Sat"_A$ is co-c.e.-complete.
] <ch05-thm-validity-ce-complete>

#proof[
  First-order completeness makes $"Val"_A$ c.e.: enumerate finite derivations
  and output their conclusions. The existing reduction
  @ch05-thm-validity-undecidable gives $H <=_m "Val"_A$, and
  @ch05-thm-halting-complete says that $H$ is c.e.-complete. Composing reductions
  shows that $"Val"_A$ is c.e.-complete.

  For $"Sat"_A$, note that syntactic negation is not an involution on codes
  (in general, the code of $not not A$ differs from the code of $A$), so we
  verify the reductions in both directions directly and treat non-sentence
  codes explicitly. Let $c_0$ be the code of a fixed valid (hence
  satisfiable) $L_A$-sentence, such as $0 = 0$. Define $f : NN arrow.r NN$ by
  mapping the code of any $L_A$-sentence $A$ to the code of $not A$, and
  mapping every non-sentence code to $c_0$. Since recognizing codes of
  $L_A$-sentences and computing codes of negations are effective, $f$ is total
  computable.
  - A sentence $A$ is satisfiable if and only if $not A$ is not valid, while
    any non-sentence code $n$ lies outside $"Sat"_A$ and satisfies
    $f(n) = c_0 in "Val"_A$, hence $f(n) in.not NN without "Val"_A$. Thus
    $n in "Sat"_A <=> f(n) in NN without "Val"_A$ for all $n in NN$, so
    $"Sat"_A <=_m NN without "Val"_A$ (equivalently
    $NN without "Sat"_A <=_m "Val"_A$, making $"Sat"_A$ co-c.e. by
    @ch05-prop-reduction).
  - Conversely, a sentence $A$ is not valid if and only if $not A$ is
    satisfiable, while any non-sentence code $n$ lies in $NN without "Val"_A$
    and maps to $f(n) = c_0 in "Sat"_A$. Thus
    $n in NN without "Val"_A <=> f(n) in "Sat"_A$ for all $n in NN$, so
    $NN without "Val"_A <=_m "Sat"_A$.
  Finally, if $B subset.eq NN$ is any co-c.e. set, then $NN without B$ is c.e.,
  so $NN without B <=_m "Val"_A$; taking complements yields
  $B <=_m NN without "Val"_A <=_m "Sat"_A$. Hence $"Sat"_A$ is
  co-c.e.-complete.
]

Restricted fragments of first-order logic remain decidable: the universal
fragment with equality in any language (MLC #("\u{00A7}")4.4, Theorem 4.4.4), first-order
logic without equality in a language with only unary predicates and unary
functions, and the Bernays--Sch#("\u{00F6}")nfinkel--Ramsey class of $exists^* forall^*$
sentences without function symbols of positive arity (constants and equality
allowed; satisfiability is decidable, hence validity is decidable for the dual
$forall^* exists^*$ class; MLC #("\u{00A7}")12.5). By contrast, two unary function symbols
with equality already suffice for undecidability.

== Presburger Arithmetic

Omitting multiplication removes the capacity to code finite sequences and yields
a decidable theory of $(ZZ, 0, 1, +, -, <)$.

#definition("Presburger arithmetic")[
  _Presburger arithmetic_ is the theory in the language ${0, 1, +, -, <}$
  axiomatized by the axioms of an ordered abelian group with $0 < 1$, the axiom
  $forall x, not (0 < x and x < 1)$, and, for each $m > 0$, the axiom
  $ forall x, D_m (x) or D_m (x+1) or dots or D_m (x + (m-1)), $
  where $D_m (t)$ abbreviates $exists y, t = m dot y$.
] <ch05-def-presburger>

Every axiom of @ch05-def-presburger plays a specific geometric or arithmetic
role. The discreteness axiom $forall x, not (0 < x and x < 1)$ rules out dense
models such as $QQ$ (where $1/2$ lies between $0$ and $1$). The residue
axioms force every element to fall into one of the $m$ congruence classes
modulo $m$. Moreover, expanding the language with the divisibility predicates
$D_m (t)$ is strictly necessary for quantifier elimination: without $D_2$, the
formula $exists y, (x = y + y)$ ("$x$ is even") cannot match any
quantifier-free formula in ${0, 1, +, -, <}$, because any quantifier-free
formula in one variable $x$ is a finite Boolean combination of linear
equations $a x = b$ and inequalities $a x < b$ ($a, b in ZZ$), whose truth
value becomes constant for sufficiently large $x > 0$ whereas parity
alternates forever.

#definition("Quantifier elimination")[
  A theory $T$ _admits quantifier elimination_ if every formula is provably
  equivalent in $T$ to a quantifier-free formula:
  $
    forall A(vec(x)), exists "quantifier-free " A' (vec(x)), quad
    (T tack.r forall vec(x), (A(vec(x)) <-> A' (vec(x)))).
  $
] <ch05-def-qe>

#example("Eliminating a quantifier in Presburger arithmetic")[
  Consider the formula
  $ phi(y) := exists x, (y < 2 dot x and 2 dot x < y + 3 and D_3 (x)) $
  over $ZZ$. Multiplying the divisibility condition by $2$ gives
  $D_3 (x) <-> D_6 (2 dot x)$. Putting $z = 2 dot x$ (which requires
  $D_2 (z)$), the formula asks for an integer $z$ satisfying $y < z < y + 3$
  along with $D_2 (z)$ and $D_6 (z)$---which simplifies to $D_6 (z)$, since $6$
  is a multiple of $2$. Between $y$ and $y + 3$ lie exactly the two integers
  $y + 1$ and $y + 2$, so $phi(y)$ is provably equivalent to the quantifier-free
  disjunction $D_6 (y + 1) or D_6 (y + 2)$.
] <ch05-ex-presburger-qe-step>

Once every formula reduces provably to a quantifier-free one, deciding
sentences becomes an effective search whenever closed quantifier-free
formulas are decidable.

#proposition("Quantifier elimination gives decidability")[
  Let $T$ be a computably axiomatized theory that admits quantifier elimination
  and such that for every quantifier-free sentence $A$, either $T tack.r A$ or
  $T tack.r not A$. Then $T$ is complete and decidable.
] <ch05-prop-qe-decidable>

#proof[
  If $T$ is inconsistent, it proves all sentences and its theoremhood problem
  is trivial. Otherwise, search through proofs from $T$ for an equivalence
  $A <-> A'$ with $A'$ a quantifier-free sentence. Quantifier elimination
  ensures that the search terminates. Then search the same proof enumeration
  for a proof of $A'$ or $not A'$. By hypothesis one exists, and consistency
  prevents both. The equivalence transfers the result to $A$, establishing
  completeness and furnishing a decision procedure.
]

#theorem("Presburger arithmetic admits quantifier elimination")[
  Every formula in the language of Presburger arithmetic is provably equivalent
  to a boolean combination of atomic formulas and formulas $D_m (t)$. Hence
  Presburger arithmetic is complete and decidable, and it is the theory of
  $(ZZ, 0, 1, +, -, <)$.
] <ch05-thm-presburger-qe>

*Proof strategy.* Induct on the quantifier depth of a formula by eliminating
one innermost existential quantifier from a conjunction of literals in
disjunctive normal form. Rescale terms so $x$ appears with coefficient $1$,
convert negative divisibilities to disjunctions via the residue axioms,
collapse multiple lower and upper bounds to the tightest pair, combine
congruences to a common modulus, and test whether the remaining interval is
wide enough to guarantee a witness.

#proof-sketch[
  It suffices to eliminate one existential quantifier from a conjunction of
  literals, since a general quantifier-free formula can be put in disjunctive
  normal form and $exists$ distributes over disjunctions. Write the conjunction as
  $B(x, vec(y))$. Convert negated equations and comparisons into disjunctions
  of equations and strict inequalities by totality and discreteness. To remove
  the coefficients of $x$, take a common positive multiple $L$ of their
  absolute values. Multiply each literal involving a coefficient $a != 0$ by
  $L slash |a|$, scaling its divisibility modulus by the same factor if it has
  one. Now substitute $z=L x$ and include the literal $D_L(z)$: otherwise the
  substitution would introduce spurious witnesses. Rearrange signs so that
  the remaining occurrences are in equations, bounds, and divisibilities in $z$.

  An equation $z=t$ permits substitution. For a divisibility $D_m(z+u)$,
  split into the $m$ cases $0 <= k < m$: in the case $z equiv_m k$, retain
  the parameter condition $u equiv_m -k$. A negated divisibility is handled
  by retaining the negated parameter condition in each case. Apply the Chinese
  remainder theorem to the resulting fixed residue requirements: an inconsistent
  choice is discarded, and a consistent choice is one residue class modulo their
  least common multiple $M$. With no residue requirements take $M=1$.

  To reduce several lower or upper bounds to one of each, split into finitely
  many cases comparing their parameter terms. If there is a lower bound
  $s < z$, the first permitted residue above $s$ occurs among $s+1, dots, s+M$.
  Test those finitely many candidates against the residue requirement and any
  upper bound. In the absence of a lower bound, use the candidates
  $t-1, dots, t-M$ below an upper bound $z < t$; with no bounds a compatible
  class is already nonempty. All the remaining tests are quantifier-free in the
  expanded language. These arguments use only the ordered-group, discreteness,
  and residue axioms.
]

#reference-note[See MLC #("\u{00A7}")12.5, Theorem 12.5.5 for the full correctness proof of
the elimination procedure, and MLC #("\u{00A7}")12.5, Proposition 12.5.2 for the reduction of
decidability to quantifier elimination. The argument above follows the book's
strategy; what is omitted is the verification that the case distinctions are
provable from the axioms, which is a finite check in each case. LAMR #("\u{00A7}")14.4
presents a decision procedure for linear integer arithmetic from the algorithmic
side.]

#corollary("Decidability of (N, +) and (Z, +)")[
  The theory of $(NN, 0, 1, +, <)$ is decidable, as is the theory of
  $(ZZ, 0, 1, +, -, <)$. In particular the set of sentences true in $(NN, +)$ is
  decidable.
] <ch05-cor-presburger>

#proof[
  The second claim is @ch05-thm-presburger-qe together with
  @ch05-prop-qe-decidable. For the first, $NN$ is definable in $ZZ$ as the set of
  nonnegative elements, so a decision procedure for the theory of $ZZ$ yields
  one for the theory of $NN$ by relativizing quantifiers.
]

#example("A sentence decided by hand")[
  The sentence $forall x, exists y, (x < y and y < x + 3)$ is true in
  $(ZZ, +, <)$: take $y = x+1$. Quantifier elimination reduces it to a
  quantifier-free statement about $0, 1, 3$, which is then checked by the
  axioms; no search over the integers is needed.
] <ch05-ex-presburger-sentence>

== Why an Infinite Domain Is Not the Obstruction

Domain cardinality does not determine decidability: every structure in the
table below has an infinite domain (and two are uncountable), yet five have
decidable first-order theories and three are undecidable.

#table(
  columns: (1.6fr, 1.5fr, 2.6fr),
  inset: 5pt,
  align: (left, left, left),
  table.header([*Structure*], [*Theory*], [*Status*]),
  [$(NN, +)$], [Presburger arithmetic], [decidable (@ch05-cor-presburger)],
  [$(ZZ, +, <)$], [additive theory of the integers], [decidable (@ch05-cor-presburger)],
  [$(QQ, +, <)$], [nontrivial divisible ordered abelian groups], [decidable (MLC #("\u{00A7}")12.5)],
  [$(RR, +, dot, <)$], [real closed fields], [decidable (MLC #("\u{00A7}")12.5, Theorem 12.5.7)],
  [$(CC, +, dot)$], [algebraically closed fields], [decidable (MLC #("\u{00A7}")12.5, Theorem 12.5.6)],
  [$(NN, +, dot)$], [first-order arithmetic], [undecidable (@ch06-inc)],
  [$(ZZ, +, dot, <)$], [first-order arithmetic], [undecidable],
  [$(QQ, +, dot)$], [first-order arithmetic], [undecidable],
)

#key-idea[The obstruction is definitional strength, not size. A theory is
undecidable when its language can define enough arithmetic to encode finite
sequences of numbers, and hence to encode computations. Multiplication on $NN$
supplies that power: with $+$ and $dot$ one can code a finite sequence by a
single number and define the graph of any computable function. Remove
multiplication and the power disappears: Presburger arithmetic cannot define
multiplication, which is why it is decidable. Add multiplication to a structure
that already has an infinite ordered domain and undecidability can appear even
though the structure has "more" points than $NN$, as $(QQ, +, dot)$ shows.]

Concretely, whenever a sound theory $T$ represents all primitive recursive
functions, Kleene's normal form gives a formula $theta_(e,x) (s)$ such that
$T$ proves $exists s, theta_(e,x) (s)$ if and only if $phi_e (x) arrow.b$, reducing the
halting problem to membership in $T$.

#example("A flawed infinitude argument")[
  Consider the argument: "$(RR, +, dot, <)$ has an uncountable domain, and no
  algorithm can examine all real numbers, so its theory is undecidable." The
  conclusion is false: the theory of real closed fields is decidable by
  quantifier elimination (Tarski; MLC #("\u{00A7}")12.5, Theorem 12.5.7). The premise
  "no algorithm can examine all elements" is irrelevant
  because quantifier elimination reasons about *formulas*, not about elements;
  the uncountability of $RR$ never enters the argument. An undecidability proof
  must establish a computational obstruction, for example by a reduction from
  an undecidable problem; size alone cannot establish one.
] <ch05-ex-infinite-flaw>

Returning to our opening questions, first-order validity is c.e.-complete and
therefore undecidable (@ch05-thm-validity-undecidable,
@ch05-thm-validity-ce-complete), because Robinson arithmetic Q's finite
axiomatization compresses halting checks into single implications $E -> A_(e,x)$.
Conversely, Presburger arithmetic shows that an infinite universe by itself
creates no undecidability: without multiplication to encode sequences, every
quantifier eliminates cleanly onto linear congruences and inequalities. Having
established the limits of first-order computability and provability, Chapter 5
turns to a syntactic model of functions and proofs themselves---the lambda
calculus and type theory.

== Exercises

#exercise("Primitive recursion practice")[
  Show from @ch05-def-primrec that the following functions are primitive
  recursive: $n |-> n!$; $(n, k) |-> binom(n, k)$; $(n, k) |-> n^k$; and
  $n |->$ the $n$-th prime, indexed from $0$ (so the $0$-th prime is $2$).
] <ch05-exer-primrec-practice>

#exercise("Bounded quantifiers")[
  Let $R subset.eq NN^(k+1)$ be a primitive recursive relation and
  $b : NN^k arrow.r NN$ primitive recursive. Show that the relations
  ${vec(x) | exists i < b(vec(x)), R(i, vec(x))}$ and
  ${vec(x) | forall i < b(vec(x)), R(i, vec(x))}$ are primitive recursive.
  Conclude that the set of primes is primitive recursive.
] <ch05-exer-bounded-quantifiers>

#exercise("Closure of decidable sets")[
  Prove @ch05-prop-decidable-closure in detail, and show that a set $S$ is
  decidable if and only if $S = f^(-1) (T)$ for some computable $f$ and some
  decidable $T$. Which direction of the equivalence uses composition of
  algorithms?
] <ch05-exer-decidable-closure>

#exercise("An alternative proof of undecidability")[
  Give a proof of @ch05-thm-halting-undecidable that proceeds by contradiction
  from @ch05-cor-no-universal rather than by constructing $g$ directly. Explain
  where the diagonalization enters.
] <ch05-exer-halting-alt>

#exercise("A reduction")[
  Using the $s$-$m$-$n$ theorem (MLC #("\u{00A7}")11.2, Theorem 11.2.5), prove that
  $H <=_m {e | phi_e (0) arrow.b}$ and that $H <=_m {e | phi_e "is total"}$.
  Which of these sets is c.e. and which is not?
] <ch05-exer-reduction-zero>

#exercise("Criticize the argument")[
  A student writes: "The set of valid formulas is c.e., and the set of
  non-valid formulas is also c.e., because we can enumerate countermodels.
  Therefore validity is decidable." Identify every false step in this argument,
  and state what would be needed to make the conclusion follow.
] <ch05-exer-flawed-ce>

#exercise("A decidable theory with an infinite domain")[
  Show that the theory of $(ZZ, +, <)$ is decidable, and explain why the
  infinitude of $ZZ$ does not conflict with decidability. Then explain why the
  same argument does not apply to $(ZZ, +, dot, <)$.
] <ch05-exer-infinite>

#exercise("The direction of a reduction")[
  Let $A <=_m B$. (a) Which of "$A$ undecidable implies $B$ undecidable" and
  "$B$ undecidable implies $A$ undecidable" is valid? Prove it and refute the other
  with a counterexample. (b) From $K <=_m H$ and the undecidability of $K$,
  conclude that $H$ is undecidable. (c) Explain why the same data cannot show that
  $K$ is undecidable, and what supplies that conclusion instead.
] <cmp-exer-reduction-direction>

#exercise("Quantifier elimination by hand")[
  In the language of Presburger arithmetic, eliminate the quantifier in (a)
  $exists x, (y < 2 dot x and 2 dot x < y + 2)$ and (b)
  $exists x, (y = 3 dot x and D_2 (x))$, identifying the modulus in (b). (c) Why
  does the procedure terminate, and where is the Chinese remainder theorem used?
] <cmp-exer-presburger>

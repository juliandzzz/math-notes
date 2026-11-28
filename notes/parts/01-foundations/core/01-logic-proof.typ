#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, proof, proof-sketch, recall, reference-note, solution, lean-source
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/01-foundations/lib.typ": reading-guide
#import "/notes/common/lean.typ": lean-snippet
#import "/notes/common/tables.typ": data-table

= Logic and Formal Language <co1>

Informal mathematical wording hides distinctions that break arguments on sight: swapping "if $A$, then $B$" with its converse turns true statements false, negating "every prime greater than $2$ is odd" changes the quantifier, and exchanging "for every $x$ there exists $y$" with "there exists $y$ for every $x$" alters who depends on whom. Even declaring a statement about $n$ leaves open whether $n$ is a fixed parameter or a bound placeholder.

To prevent these ambiguities across the rest of these notes, this chapter fixes a symbolic grammar for propositional claims and first-order assertions---terms, predicates, equality, and quantifiers---and separates truth under an assignment from the validity of an argument. Set theory, relations, functions, and formal semantics will be constructed on top of this language in later chapters.

#prerequisites[
  - *Formal Core:* None; this chapter opens the Core sequence and establishes the logical vocabulary used everywhere later.
  - *Informal intuition (for motivation only):* Familiar integer properties (prime, even, $<$, $=$) and ordinary informal reasoning illustrate examples before sets and functions are formally built in #ref(<co2>)--@co4.
]

#heading(level: 2, numbering: none)[Reading Guide]

#reading-guide((
  ([Propositions, connectives, and truth tables], [MLC #("\u{00A7}")#("\u{00A7}")3.1--3.2], [LAMR #("\u{00A7}")4.1], [TPIL #("\u{00A7}")3.3]),
  ([Predicates and quantifiers], [MLC #("\u{00A7}")#("\u{00A7}")5.1--5.2], [LAMR #("\u{00A7}")10.3], [TPIL #("\u{00A7}")4.1]),
  ([Signatures, terms, and formulas], [MLC #("\u{00A7}")#("\u{00A7}")1.1--1.3], [---], [---]),
  ([Proof strategies and methods], [MLC #("\u{00A7}")#("\u{00A7}")8.1, 8.6], [LAMR #("\u{00A7}")8.6], [TPIL #("\u{00A7}")#("\u{00A7}")3.3--3.4]),
))

== Propositions and Connectives <co1-sec-propositions>

Propositional logic evaluates an argument solely from how its component claims are combined, ignoring the internal subject matter of the atomic claims. It is the first of the two languages of this chapter: the second, the first-order language of @co1-sec-language, adds terms, predicates, equality, and quantifiers on top of these connectives.

#definition("Proposition")[
  A _proposition_ is a declarative claim to which, in the context under discussion, exactly one of the two truth values _true_ and _false_ applies. A question or an instruction is not a proposition, and an expression with an unspecified variable may fail to express a proposition until a value is assigned to that variable.
] <co1-def-proposition>

The declarative claims "7 is prime" and "7 is even" are propositions (true and false respectively), whereas "$n$ is prime" has no truth value until $n$ is specified. A propositional letter such as $P$ abstracts away internal content and stands for an unspecified proposition.

#definition("Formula")[
  Fix a countably infinite supply of propositional letters $P, Q, R, dots$ and the falsehood constant $bot$. The _propositional formulas_ are built in finitely many steps by the grammar
  $
    A " ::= " P mid(|) bot mid(|) (A and B) mid(|) (A or B) mid(|) (A -> B),
  $
  where $P$ is a propositional letter and $A, B$ are formulas. Negation, truth, and the biconditional are abbreviations, not further clauses:
  $
    not A := (A -> bot), quad top := (bot -> bot), quad (A <-> B) := ((A -> B) and (B -> A)).
  $
  Here $A$ and $B$ are metavariables ranging over formulas; a formula is an actual finite expression, not the metavariable used to describe it. Parentheses record how a formula is built, and the abbreviations inherit their parentheses from the formula they abbreviate.
] <co1-def-formula>

Unlike a propositional letter, whose truth value varies with the assignment, $bot$ is fixed to false under every assignment, providing a permanent contradiction from which negation $not A := (A -> bot)$ and truth $top := (bot -> bot)$ are defined. A compound formula such as $P and Q$ records only the logical combination of $P$ and $Q$, independent of the subject matter of the propositions substituted for them.

#definition("Connectives")[
  The _connectives_ are operators that form a compound formula from one or two formulas. The primitive connectives are $bot$, $and$, $or$, and $->$; negation and the biconditional are the abbreviations of @co1-def-formula, whose truth conditions below follow from the abbreviations. Their meaning is fixed by the following truth conditions: $not A$ is true exactly when $A$ is false; $A and B$ is true exactly when both are true; $A or B$ is true when at least one is true; $A -> B$ is false exactly when $A$ is true and $B$ is false; and $A <-> B$ is true exactly when $A$ and $B$ have the same truth value. The word "or" is inclusive: when both $A$ and $B$ are true, $A or B$ is true. The biconditional is also an abbreviation for $(A -> B) and (B -> A)$, and may be read "$A$ if and only if $B$."
] <co1-def-connective>

Writing $1$ for true and $0$ for false gives the truth table for the five connectives:

#data-table(
  (
    ([$0$], [$0$], [$1$], [$0$], [$0$], [$1$], [$1$]),
    ([$0$], [$1$], [$1$], [$0$], [$1$], [$1$], [$0$]),
    ([$1$], [$0$], [$0$], [$0$], [$1$], [$0$], [$0$]),
    ([$1$], [$1$], [$0$], [$1$], [$1$], [$1$], [$1$]),
  ),
  columns: 7,
  align: center,
  header: ([$A$], [$B$], [$not A$], [$A and B$], [$A or B$], [$A -> B$], [$A <-> B$]),
)

Unlike $A and B$, $A or B$, and $A <-> B$, implication is asymmetric: the row $A=0, B=1$ evaluates to $1$ whereas $A=1, B=0$ evaluates to $0$. Material implication $A -> B$ rules out only the single case in which $A$ is true and $B$ is false; it neither asserts $A$ nor claims any causal link from $A$ to $B$, so a false antecedent satisfies $A -> B$ vacuously.

#example("Material implication and vacuous truth")[
  Consider the claim "if $n$ is divisible by $4$, then $n$ is even," written $P -> Q$. When $n = 4$, both $P$ and $Q$ are true, so $P -> Q$ evaluates to $1$. When $n = 2$, $P$ is false and $Q$ is true; when $n = 3$, both $P$ and $Q$ are false. In both cases the antecedent is false, so $P -> Q$ evaluates to $1$ vacuously---the conditional holds for every integer $n$, even though $n = 2$ falsifies the converse $Q -> P$.
] <co1-ex-implication>

Parentheses in the grammar enforce unique parsing, which step-by-step truth evaluation below relies on. When parentheses are omitted, precedence runs from tightest to loosest as negation, conjunction, disjunction, implication, and biconditional, and implication associates to the right: $A -> B -> C$ abbreviates $A -> (B -> C)$.

== Truth Assignments and Validity <co1-sec-validity>

Because @co1-def-formula builds every compound formula step by step from propositional letters and $bot$ using one outermost connective at each step, fixing truth values on the propositional letters uniquely determines the value of any formula by evaluating connectives from the inside out (formalized later via recursion in @co5 and unique parsing in @co7). Everything in this section concerns the propositional language; the semantics of the first-order language, in which the truth of a formula depends on a variable assignment in a structure, is developed in @co7.
In the symbolic characterizations below, we use $forall$ ("for all"), $exists$ ("there exists"), $==>$ ("implies"), and $<=>$ ("if and only if") as mathematical metalanguage shorthand for claims _about_ formulas, keeping them visually distinct from the object-language connectives $->$ and $<->$ inside a formula.

#definition("Truth assignment")[
  A _truth assignment_ is a function $v$ mapping the propositional letters to ${0, 1}$. It extends uniquely to all formulas by $v(bot) = 0$ and the recursive truth clauses
  $
    v(A and B) = 1 &<=> (v(A) = 1 and v(B) = 1), \
    v(A or B) = 1 &<=> (v(A) = 1 or v(B) = 1), \
    v(A -> B) = 1 &<=> (v(A) = 1 ==> v(B) = 1),
  $
  from which the abbreviations $not A := (A -> bot)$ and $(A <-> B) := ((A -> B) and (B -> A))$ yield $v(not A) = 1 <=> v(A) = 0$ and $v(A <-> B) = 1 <=> v(A) = v(B)$.
] <co1-def-truth-assignment>

Because a formula is finite, only finitely many letters occur in it. Its value under $v$ depends only on the values assigned to those letters, even if the language contains infinitely many letters. Thus a truth table can decide whether a propositional formula is true under every possible assignment.

#example("Evaluating a compound formula")[
  Let $A = ((P -> Q) and not (Q and R))$ and fix an assignment with $v(P) = 0$, $v(Q) = 1$, and $v(R) = 0$. Evaluating inside out gives $v(P -> Q) = 1$ (false antecedent), $v(Q and R) = 0$, hence $v(not (Q and R)) = 1$, and therefore $v(A) = 1$. Changing $v(R)$ to $1$ flips $v(Q and R)$ to $1$, making $v(not (Q and R)) = 0$ and $v(A) = 0$; no other letters affect $v(A)$.
] <co1-ex-eval-compound>

#definition("Tautology, contradiction, and satisfiability")[
  A formula $A$ is a _tautology_ (written $models A$) if $v(A) = 1$ for every truth assignment $v$, a _contradiction_ if $v(A) = 0$ for every $v$, and _satisfiable_ if $v(A) = 1$ for at least one $v$:
  $
    models A &<=> forall v, (v(A) = 1), \
    A "is a contradiction" &<=> forall v, (v(A) = 0), \
    A "is satisfiable" &<=> exists v, (v(A) = 1).
  $
] <co1-def-tautology>

For example, $P or not P$ is a tautology and $P and not P$ is a contradiction. Satisfiability is strictly weaker than tautology: $P and Q$ holds on one row of the truth table and fails on the other three, so it is satisfiable without being a tautology. A formula that is true under at least one assignment and false under at least one---equivalently, satisfiable without being a tautology---is called _contingent_.

#definition("Logical equivalence")[
  Formulas $A$ and $B$ are _logically equivalent_, written $A equiv B$, if they have the same value under every truth assignment:
  $
    A equiv B quad <=> quad forall v, (v(A) = v(B)).
  $
  Agreeing on a single assignment does not suffice: $P$ and $Q$ both take value $1$ when both are true, yet they are not logically equivalent because they differ when $P$ is true and $Q$ is false.
] <co1-def-equivalence>

#theorem("Biconditional and logical equivalence")[
  Formulas $A$ and $B$ are logically equivalent if and only if $A <-> B$ is a tautology.
] <co1-thm-biconditional-equivalence>

#proof[
  By the truth condition for $A <-> B$, for any assignment $v$ the biconditional has value $1$ exactly when $v(A)=v(B)$. It is a tautology exactly when this equality holds for every $v$, which is the definition of $A equiv B$.
]

The next equivalence is the semantic basis for contrapositive proof in @co1-sec-strategies.

#proposition("Contrapositive equivalence")[
  For any formulas $A$ and $B$, $A -> B$ is logically equivalent to $not B -> not A$.
] <co1-prop-contrapositive>

#proof[
  Under a truth assignment, both implications are false exactly in the case $v(A)=1$ and $v(B)=0$. Indeed, that case falsifies $A -> B$ by its truth condition, and it makes $not B$ true and $not A$ false, so it also falsifies $not B -> not A$. In each of the other three cases both implications are true. Their values therefore agree under every assignment, as required.
]

Unlike the contrapositive, the converse $B -> A$ is not logically equivalent to $A -> B$: when $A$ is "an integer is divisible by $4$" and $B$ is "it is even," $A -> B$ holds for every integer while $B -> A$ fails for $2$.

#definition("Validity of an argument")[
  An _argument_ consists of premises $Gamma$ and a proposed conclusion $C$. It is _valid_, written $Gamma models C$, if every truth assignment making all premises in $Gamma$ true also makes $C$ true:
  $
    Gamma models C quad <=> quad forall v, ((forall A in Gamma, v(A) = 1) ==> v(C) = 1).
  $
  Its negation characterizes a _counterexample_---a truth assignment satisfying all premises while falsifying the conclusion:
  $
    exists v, ((forall A in Gamma, v(A) = 1) and v(C) = 0).
  $
  When $Gamma = emptyset$, the premise condition holds vacuously, so $emptyset models C$ reduces to $models C$ ($C$ is a tautology).
] <co1-def-argument-validity>

For example, the argument from $P -> Q$ and $P$ to $Q$ is valid: an assignment satisfying the two premises must satisfy $Q$ by the truth condition for implication. But the argument from $P -> Q$ and $Q$ to $P$ is invalid. Assigning $P=0$ and $Q=1$ makes both premises true and the conclusion false; such an assignment is a _counterexample_ to the argument.

Both _affirming the consequent_ (inferring $P$ from $P -> Q$ and $Q$) and _denying the antecedent_ (inferring $not Q$ from $P -> Q$ and $not P$) fail on the same counterexample $P=0$, $Q=1$, which satisfies the premises and falsifies the conclusion. Because validity quantifies over all truth assignments, one such assignment suffices to refute both arguments.

== Basic Logical Equivalences <co1-sec-equivalences>

The following laws preserve truth value under every assignment. Each row records one or two standard replacements.

#data-table(
  (
    ([Double negation], [$not not P equiv P$]),
    ([De Morgan], [$(not (P and Q)) equiv ((not P) or (not Q)) quad (not (P or Q)) equiv ((not P) and (not Q))$]),
    ([Material implication], [$(P -> Q) equiv ((not P) or Q)$]),
    ([Contraposition], [$(P -> Q) equiv (not Q -> not P)$]),
    ([Biconditional], [$(P <-> Q) equiv ((P -> Q) and (Q -> P))$]),
    ([Commutativity], [$((P and Q) equiv (Q and P)) quad ((P or Q) equiv (Q or P))$]),
    ([Associativity], [$(((P and Q) and R) equiv (P and (Q and R))) quad (((P or Q) or R) equiv (P or (Q or R)))$]),
    ([Distributivity], [$((P and (Q or R)) equiv ((P and Q) or (P and R))) quad ((P or (Q and R)) equiv ((P or Q) and (P or R)))$]),
    ([Absorption], [$((P and (P or Q)) equiv P) quad ((P or (P and Q)) equiv P)$]),
    ([Idempotence], [$((P and P) equiv P) quad ((P or P) equiv P)$]),
    ([Identity], [$((P and top) equiv P) quad ((P or bot) equiv P)$]),
    ([Domination], [$((P or top) equiv top) quad ((P and bot) equiv bot)$]),
    ([Negation], [$((P or not P) equiv top) quad ((P and not P) equiv bot)$]),
  ),
  columns: (auto, 1fr),
  header: ([Law], [Equivalence]),
)

By @co1-thm-biconditional-equivalence, an equivalence is certified by checking that its biconditional is a tautology. For example, the following truth table checks one De Morgan law:

#data-table(
  (
    ([$0$], [$0$], [$1$], [$1$]),
    ([$0$], [$1$], [$1$], [$1$]),
    ([$1$], [$0$], [$1$], [$1$]),
    ([$1$], [$1$], [$0$], [$0$]),
  ),
  columns: (auto, auto, 1fr, 1fr),
  align: center,
  header: ([$A$], [$B$], [$not (A and B)$], [$not A or not B$]),
)

The two computed columns agree on all four assignments, so their biconditional is a tautology and @co1-thm-biconditional-equivalence gives the stated logical equivalence. For distributivity of $and$ over $or$, if $P$ is true, both sides reduce to $Q or R$; if $P$ is false, both sides are false. Thus the sides agree in every case, and their biconditional is a tautology as well.

#proposition("Validity and tautological implication")[
  Let $Gamma$ be a finite set of formulas, let $C$ be a formula, and write $and.big Gamma$ for the conjunction of the premises (with $top$ when $Gamma$ is empty).
  $
    Gamma models C quad <=> quad models ((and.big Gamma) -> C).
  $
] <co1-prop-validity-tautology>

#proof[
  A truth assignment makes $and.big Gamma$ true exactly when it makes every premise true. The implication is false exactly when all premises are true and $C$ is false, which is precisely a counterexample to validity. Hence the argument is valid exactly when the implication is a tautology.
]

The next table lists tautologies as valid inference patterns:

#data-table(
  (
    ([$P or not P$], [Excluded middle]),
    ([$not (P and not P)$], [Non-contradiction]),
    ([$P -> P$], [Identity]),
    ([$P -> (Q -> P)$], [Weakening]),
    ([$((P -> Q) and P) -> Q$], [Modus ponens]),
    ([$((P -> Q) and not Q) -> not P$], [Modus tollens]),
    ([$((P -> Q) and (Q -> R)) -> (P -> R)$], [Hypothetical syllogism]),
    ([$((P or Q) and not P) -> Q$], [Disjunctive syllogism]),
    ([$((P -> R) and (Q -> R)) -> ((P or Q) -> R)$], [Proof by cases]),
  ),
  columns: (1fr, auto),
  header: ([Tautology], [Inference pattern]),
)

Two rules for implication move in opposite directions with respect to temporary assumptions:

- *Modus ponens* uses an implication forward: given $P$ and $P -> Q$ already established, infer $Q$ (neither premise is a temporary assumption to be discharged).
- *Direct proof* of $P -> Q$ (@co1-sec-strategies) establishes an implication: temporarily assume $P$, derive $Q$, and *discharge* (close) the temporary assumption $P$ to conclude $P -> Q$.

Modus tollens applies contraposition to infer $not P$ from $P -> Q$ and $not Q$. Proof by cases discharges the separate $P$ and $Q$ branches described in @co1-sec-strategies.

#remark("Classical and intuitionistic logic")[
  The semantics here is classical and two-valued. Double-negation elimination and excluded middle depend on that setting; so do the implications $(P -> Q) -> (not P or Q)$ and $not (P and Q) -> (not P or not Q)$, while their converses are intuitionistically valid. As an optional forward signpost, when deductive calculi are formalized in @co8, double-negation elimination (DNE) marks the boundary separating classical from intuitionistic logic, and Part III studies constructive proof theory further.
] <co1-rem-classical-logic>

== Predicates and Quantifiers <co1-sec-quantifiers>

Propositional letters leave internal structure unanalyzed. To express that a property holds of every object, or of at least one object, we need variables that range over a specified domain and predicates whose truth depends on those variables. This section states the semantics of predicates directly on a domain; @co1-sec-language then gives the syntactic presentation, in which a signature fixes the available predicate symbols.

#definition("Predicate")[
  Let $D$ be a nonempty domain of objects. An _n-ary predicate_ $P$ on $D$ assigns a truth value $P(a_1, dots, a_n) in {0, 1}$ to every ordered $n$-tuple $(a_1, dots, a_n)$ of elements of $D$. A unary predicate is a property of individual elements; a binary predicate is a property of pairs.
] <co1-def-predicate>

On the integers, "is even" is a unary predicate and "is less than" is a binary predicate. An expression such as $E(n)$ is not a proposition on its own; it acquires a truth value only after $n$ is assigned a specific integer or bound by a quantifier.

#definition("Quantifiers")[
  The universal quantifier $forall x$ asserts that a predicate holds for every element of the domain, and the existential quantifier $exists x$ asserts that it holds for at least one element:
  $
    forall x, P(x) &<=> forall a in D, P(a), \
    exists x, P(x) &<=> exists a in D, P(a).
  $
  The unique-existence quantifier $exists! x$ asserts that exactly one element satisfies the predicate:
  $
    exists! x, P(x) quad <=> quad exists a in D, (P(a) and forall b in D, (P(b) ==> b = a)).
  $
  If a formula contains other free variables, these clauses are read with their values held fixed while the quantified variable ranges over $D$.
] <co1-def-quantifier>

The scope of a quantifier, and the induced distinction between bound and free occurrences of a variable, is defined once and for all in @co1-sec-language (@ch01-def-free-vars); the same convention governs the predicate notation used here.

Proofs by contradiction and contraposition regularly negate quantified hypotheses or goals; the next equivalences govern that step.

#proposition("Negation of quantifiers")[
  For every predicate $P$ on a domain $D$,
  $
    not (forall x, P(x)) equiv exists x, not P(x), quad
    not (exists x, P(x)) equiv forall x, not P(x).
  $
] <co1-prop-negation-quantifiers>

#proof[
  The statement $forall x P(x)$ is true exactly when $P(a)$ is true for every $a in D$. Its negation is true exactly when there is an element $a in D$ for which $P(a)$ is false, which is the truth condition for $exists x not P(x)$. Similarly, $exists x P(x)$ is true exactly when there is at least one $a$ with $P(a)$ true. Its negation says that no such $a$ exists, equivalently that $P(a)$ is false for every $a$, which is $forall x not P(x)$.
]

#proposition("Standard quantifier laws")[
   Let $D$ be a nonempty domain, let $P$ and $Q$ be predicates on $D$, and let $R$ be a binary predicate on $D$.
   + $ (forall x, (P(x) and Q(x))) equiv ((forall x, P(x)) and (forall x, Q(x))). $
   + $ (exists x, (P(x) or Q(x))) equiv ((exists x, P(x)) or (exists x, Q(x))). $
   + $ (forall x, forall y, R(x,y)) equiv (forall y, forall x, R(x,y)). $
   + $ (exists x, exists y, R(x,y)) equiv (exists y, exists x, R(x,y)). $
   + $ (exists y, forall x, R(x,y)) -> (forall x, exists y, R(x,y)). $ The converse fails, as the quantifier-order counterexample in the following paragraph shows.
] <co1-prop-quantifier-laws>

#proof[
  (1) Both sides hold precisely when $P(a)$ and $Q(a)$ are both true for every $a in D$.
  (2) The left side holds iff some $a in D$ makes $P(a)$ or $Q(a)$ true, which holds iff either some $a in D$ satisfies $P(a)$ or some $a in D$ satisfies $Q(a)$.
  (3) Both sides assert that $R(a, b)$ holds for every ordered pair $(a, b)$ of elements of $D$.
  (4) Both sides assert that $R(a, b)$ holds for at least one pair $(a, b)$ from $D$.
  (5) Assume $exists y, forall x, R(x, y)$, and pick a witness $y_0 in D$ such that $R(a, y_0)$ holds for every $a in D$. Then for any given $a in D$, choosing $y = y_0$ witnesses $exists y, R(a, y)$; hence $forall x, exists y, R(x, y)$.
]

#remark("Pulling out independent clauses")[
   If $x$ is not free in $P$, the following pull-out laws hold:
   $ forall x, (P and Q(x)) equiv (P and forall x, Q(x)). $
   $ forall x, (P -> Q(x)) equiv (P -> forall x, Q(x)). $
   $ exists x, (P or Q(x)) equiv (P or exists x, Q(x)). $
   $ exists x, (Q(x) -> P) equiv ((forall x, Q(x)) -> P). $
   Two mixed laws hold only in the stated direction:
   $ ((forall x, P(x)) or (forall x, Q(x))) -> (forall x, (P(x) or Q(x))). $
   $ (exists x, (P(x) and Q(x))) -> ((exists x, P(x)) and (exists x, Q(x))). $
   On $D={0,1}$, let $P(x)$ hold only at $0$ and $Q(x)$ only at $1$. Then every element satisfies $P(x) or Q(x)$, but neither predicate holds everywhere; this refutes the converse of the first mixed law. Both predicates have witnesses but no element satisfies both, refuting the converse of the second.
] <co1-rem-pull-out-laws>

Quantifier order determines whether a witness may depend on an earlier variable. While $exists y forall x R(x,y)$ always implies $forall x exists y R(x,y)$ (one uniform witness serves every $x$), the converse fails: on $D={0,1}$ with $R(x,y)$ defined as $x=y$, choosing $y=x$ verifies $forall x exists y R(x,y)$, whereas $exists y forall x R(x,y)$ is false because neither $0$ nor $1$ equals both elements.

== The First-Order Language <co1-sec-language>

A propositional letter leaves a statement's internal structure invisible. A first-order
language makes that structure explicit: a signature fixes the available function and
relation symbols, terms name elements, and formulas are the assertions built from them.
The definitions here fix the syntax used throughout the book; @co7 later studies this
same grammar as a mathematical object, proving unique parsing and formalizing
substitution and model interpretation.

#definition("Language, or signature")[
  A _language_ (also called a _signature_) is a triple $L = (F, R, a)$ where $F$ and
  $R$ are disjoint sets of symbols and $a : F union R -> NN$ assigns to each symbol a
  natural number, its _arity_. Elements of $F$ are _function symbols_, elements of $R$
  are _relation symbols_ (also called _predicates_). A function symbol of arity $0$ is
  a _constant symbol_; a relation symbol of arity $0$ is a propositional constant.
] <ch01-def-language>

#example("Three familiar signatures")[
  (i) The language of groups has $F = {e, "mul", "inv"}$ with arities $0, 2, 1$
  respectively, and no relation symbols, so $R = emptyset$. (ii) The language of graphs
  has no function symbols and a single binary relation symbol $E$. (iii) The language of
  arithmetic has $F = {0, s, +, dot}$ with arities $0, 1, 2, 2$ and $R = {<, lt.eq}$
  with arity $2$. Equality is omitted from $F union R$ because it is a logical symbol
  fixed across every language (@ch01-def-equality). The function symbol $"mul"$ is
  written in place of $dot$ so that $dot$ remains reserved for arithmetic multiplication.
] <ch01-ex-languages>

#remark("Terminology")[
  MLC uses "language" where other texts write "signature" or "vocabulary"; all three name
  the triple $L = (F, R, a)$, and a structure interpreting it is an _$L$-structure_.
  Calling $L$ a _first-order_ language reflects the quantifier restriction introduced
  below rather than any feature of the signature: variables range only over elements of
  the universe, not over relations or functions.
]

#definition("Terms of a language")[
  Let $L = (F, R, a)$ be a language and fix a countably infinite stock of _variables_
  $x_0, x_1, x_2, dots$, disjoint from $F union R$. The _terms_ of $L$ are given by the
  inductive grammar
  $
    t " ::= " & x \
          &| f(t_1, dots, t_n) & "with " f in F, thin a(f) = n >= 0,
  $
  where $x$ is a variable and $t_1, dots, t_n$ are terms. Equivalently, the terms are
  the smallest set of strings over the alphabet
  $F union R union {x_0, x_1, dots} union {(, ), comma}$ containing every variable and
  constant symbol and closed under $(t_0, dots, t_(k-1)) |-> f (t_0, dots, t_(k-1))$
  for every $f in F$ of arity $k > 0$. Minimality excludes malformed strings and ensures
  every term is built in finitely many steps from variables and constants (the basis
  for induction and unique parsing, proved formally in @co5 and @co7).
] <ch01-def-terms>

#example("Terms in three languages")[
  In the language of groups, $x_0$, $e$, $x_0 "mul" x_1$ and
  $(x_0 "mul" x_1) "mul" "inv"(x_0)$ are terms. In the language of graphs the only
  terms are the variables, since there are no function symbols. In the language of
  arithmetic, $s(s(0))$ and $x_1 dot s(x_0)$ are terms; the first is the standard
  numeral for $2$.
] <ch01-ex-terms>

Equality is treated as a logical symbol rather than as part of a signature, so every
language has it with the same meaning.

#definition("Equality as a logical symbol")[
  The symbol $=$ is a distinguished binary relation symbol present in every language and
  interpreted in every structure by the identity relation. Thus $s = t$ is a formula for
  any terms $s, t$, regardless of the signature, and its meaning is fixed by the
  semantics rather than by the axioms of a theory.
] <ch01-def-equality>

#definition("Formulas of a first-order language")[
  Let $L = (F, R, a)$ be a language. The _formulas_ of $L$ are given by the inductive
  grammar
  $
    phi " ::= " & bot \
          &| s = t \
          &| R_0 (t_0, dots, t_(n-1)) & "with " R_0 in R, thin a(R_0) = n >= 0 \
          &| (phi and psi) \
          &| (phi or psi) \
          &| (phi -> psi) \
          &| (forall x, phi) \
          &| (exists x, phi),
  $
  where $s, t, t_0, dots, t_(n-1)$ are terms, $x$ is a variable, and $phi, psi$ are
  formulas; $not phi$ abbreviates $phi -> bot$, as in @co1-def-formula. Formulas of the
  second and third forms are _atomic_. A formula with no free variables is a _sentence_.
] <ch01-def-formulas>

#example("Atomic formulas, compound formulas, and quantifier scope")[
  In the language of arithmetic, $s(0) + x_0 = x_1$ and $x_0 < s(x_0)$ are atomic formulas. Parentheses fix the reach of each quantifier: in $((forall x_0, R(x_0, x_1)) -> S(x_0))$, the quantifier $forall x_0$ binds only the $x_0$ inside $R(x_0, x_1)$ and leaves the $x_0$ in $S(x_0)$ outside its scope, whereas in $forall x_0, (R(x_0, x_1) -> S(x_0))$ both occurrences of $x_0$ are bound.
] <co1-ex-scope>

#definition("Free and bound variables")[
  For a term $t$, let $op("vars")(t)$ be the set of variables occurring in it. For a formula $A$, the set $op("fv")(A)$ of its _free variables_ is defined recursively along the structure of $A$:
  $
    op("fv")(bot) &= emptyset, \
    op("fv")(s = t) &= op("vars")(s) union op("vars")(t), \
    op("fv")(R_0 (t_0, dots, t_(k-1))) &= union.big_(i < k) op("vars")(t_i), \
    op("fv")(A star B) &= op("fv")(A) union op("fv")(B) quad (star in {and, or, ->}), \
    op("fv")(forall x, A) = op("fv")(exists x, A) &= op("fv")(A) without {x}.
  $
  An occurrence of $x$ in $A$ is _bound_ if it lies inside a quantifier $forall x$ or $exists x$ in $A$, and _free_ otherwise.
] <ch01-def-free-vars>

#example("Free and bound occurrences")[
  Let $A = forall x, (R(x, y) -> exists y, S(x, y))$ in a language with two binary
  relation symbols. The occurrence of $x$ in $R(x, y)$ is bound by $forall x$, as is the
  occurrence of $x$ in $S(x, y)$; the occurrence of $y$ in $R(x, y)$ is free, while the
  occurrence of $y$ in $S(x, y)$ is bound by $exists y$. Hence $op("fv")(A) = {y}$, and
  $A$ is not a sentence.
] <ch01-ex-free-bound>


== Proof Strategies <co1-sec-strategies>

The formal calculus is developed later in @co8, but the proof patterns used in ordinary mathematics and throughout #ref(<co2>)--@co6 can be described now. Each is a way of organizing an argument rather than an additional assumption about the objects under discussion.

A _direct proof_ of $A -> B$ assumes $A$ temporarily, derives $B$, and then *discharges* (closes) that temporary assumption to conclude $A -> B$ (the reverse direction to modus ponens, which takes $A$ and $A -> B$ as given and infers $B$ without discharging an assumption).

A _contrapositive proof_ proves $not B -> not A$ instead; by @co1-prop-contrapositive this is classically equivalent to $A -> B$.

A _proof by contradiction_ of $C$ assumes $not C$ and derives a contradiction. Proving a negated statement $not A$ by assuming $A$ and deriving a contradiction is the special case that needs no double-negation elimination.

A _proof by cases_ uses a disjunction $A or B$: derive the goal once from $A$ and once from $B$, closing both case assumptions.

An _existence proof_ exhibits a witness $a$ and verifies $P(a)$. A _uniqueness proof_ adds that any two objects satisfying $P$ are equal.

#example("Three strategies on integer parity")[
  As an informal illustration on the integers, consider the claim "if $n^2$ is even, then $n$ is even." A direct attempt starts from $n^2 = 2k$ and stalls when trying to take a square root inside $ZZ$. Using the _contrapositive_ instead: assume $n$ is odd, so $n = 2m + 1$, whence $n^2 = 2(2m^2 + 2m) + 1$ is odd. Equivalently, a _proof by contradiction_ assumes $n^2$ is even and $n$ is odd, reaching the same clash that $n^2$ is both even and odd. Testing the two _cases_ "$n$ is even" and "$n$ is odd" handles parity claims cleanly.
] <co1-ex-strategies>

#key-idea[
  Propositional logic fixes the truth tables of $bot$, $and$, $or$, $->$, and $<->$ and isolates material implication and logical equivalence (@co1-def-connective, @co1-def-equivalence), while first-order signatures, terms, formulas, and free versus bound variables (@ch01-def-language, @ch01-def-terms, @ch01-def-formulas, @ch01-def-free-vars) provide the exact formal syntax on which sets, relations, functions, structures, and deductive calculi are built.
]

In @co2, we take this logical vocabulary as our working language and construct set operations, power sets, indexed families, and ordered pairs inside a fixed ambient set.

== Exercises

#exercise[Construct a truth table for each of $A -> (B -> A)$, $(A -> B) -> (B -> A)$, and $A and not A$. Classify each as a tautology, contradiction, or contingent formula (true under some assignments and false under others). Use the tables to decide whether $not(A and B)$ and $not A or not B$ are logically equivalent.] <co1-exer-truth-table>

#exercise[Give a truth assignment showing that affirming the consequent is invalid. Then give a truth assignment showing that denying the antecedent is invalid. State the value of every premise and conclusion under each assignment.] <co1-exer-fallacies>

#exercise[For an arbitrary domain $D$ and predicate $P$, prove both quantifier-negation equivalences of @co1-prop-negation-quantifiers directly from the meanings of $forall$ and $exists$. Explain why the two equivalences use opposite quantifiers.] <co1-exer-quantifier-negation>

#exercise[Let $D={0,1}$ and define $R(x,y)$ to hold exactly when $x=y$. Determine the truth values of $forall x exists y R(x,y)$ and $exists y forall x R(x,y)$. Explain why reversing the quantifier order changes the statement.] <co1-exer-quantifier-order>

#exercise[On the domain $D={0,1,2}$, let $P(x)$ mean $x=2$. Prove $exists! x P(x)$ by exhibiting a witness and proving uniqueness. Express the uniqueness part with quantifiers.] <co1-exer-unique-existence>

#exercise[Use a truth table to prove the exportation equivalence $((P and Q) -> R) equiv (P -> (Q -> R))$.] <co1-exer-equivalence-laws>

#exercise[On $D={0,1}$, let $P(x)$ hold exactly when $x=0$ and let $Q(x)$ hold everywhere. Show that $forall x, (P(x) and Q(x))$ is false while $P(0)$ and $forall x, Q(x)$ are true. Explain why this does not contradict @co1-rem-pull-out-laws, which requires $x$ not free in $P$.] <co1-exer-quantifier-laws>
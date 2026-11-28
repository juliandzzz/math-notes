#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note, solution, lean-source
#import "/notes/common/lean.typ": lean-snippet
#import "/notes/common/references.typ": part-ref

= Advanced Model Theory and Expressive Power <adv01>

Extending first-order logic to second-order and higher-order quantification recovers categoricity of arithmetic and definability of finiteness and graph connectivity, at the cost of losing completeness and compactness. Separating truth in a structure ($M models phi$), theory consequence ($T models phi$), and validity ($models phi$), and replacing classical truth tables with Kripke forcing, isolates which validities depend on classical semantics and unrestricted model classes.

== Second-Order and Higher-Order Logic

First-order quantifiers range only over elements of $|M|$. Expressing properties such
as connectedness of an undirected graph---that no proper nonempty subset of vertices is
closed under adjacency---requires quantifying over relations as well as individuals.

#definition("Second-order language")[
  Let $L = (F, R, a)$ be a first-order language. The _second-order language_ over $L$
  is a many-sorted language with the following sorts: the _first-order_ sort, whose
  variables are those of $L$; and, for each $n >= 1$, an $n$-ary _relation sort_, whose
  variables are written $X^n, Y^n, dots$. The signature of $L$ is available on the
  first-order sort, and for each $n$ there is an application symbol $"app"_n$
  taking an $n$-ary relation and $n$ individuals to a formula. Formulas are built from
  atomic formulas by the propositional connectives and by quantifiers over *either*
  kind of sort. The logic is completed by the _comprehension schema_
  $ exists X^n forall x_0, dots, x_(n-1), (X^n (x_0, dots, x_(n-1)) <-> A) $
  for every formula $A$ in which $X^n$ is not free, and by the _extensionality axiom_
  for relations: if two $n$-ary relations hold of exactly the same tuples, they are
  equal.
] <ch01-def-second-order>

In #part-ref(<ch01-def-second-order>, [the second-order language]), the comprehension
schema ensures that every formula $A$ with free individual variables is realized by an
object-language relation variable rather than remaining merely a metatheoretic subset,
enabling second-order quantifiers to range over definable properties. Extensionality
identifies coextensive relations and is optional: dropping it yields an intensional
second-order logic closer to type theory.

#example("Connected graphs, in second-order logic")[
  A graph is a structure for the language with one binary relation symbol $E$. We mean
  here an *undirected* graph, so $E$ is a symmetric and irreflexive edge relation, and a
  *path* from $u$ to $v$ of length $n$ is a sequence $x_0, dots, x_n$ with $x_0 = u$,
  $x_n = v$ and $E(x_i, x_(i+1))$ for each $i$. Such a graph is _connected_ if its only
  subsets closed under adjacency are the empty set and the whole vertex set, which is
  expressed by
  $ forall X, ((exists x, X(x) and forall u, forall v, (X(u) and E(u, v) -> X(v)))
    -> forall x, X(x)) $,
  a second-order sentence with one unary relation variable. The expressive gain is
  genuine: no first-order sentence defines the class of connected graphs. Suppose $phi$
  did; let $c, d$ be new constants and let $chi_n$ say that there is no path of length
  $n$ from $c$ to $d$, which is first-order expressible. Every finite subset of
  ${phi} union {chi_n : n in NN}$ has a model, namely a long enough undirected path
  with $c$ and $d$ at its ends, which is a connected graph; by compactness the whole set
  has a model $M$, which is connected because $M models phi$, yet $c$ and $d$ are joined
  by no path in $M$.

  The word *connected* is reserved throughout these notes for the undirected notion just
  defined. For a *directed* graph --- where $E$ need not be symmetric --- the corresponding
  property is that every vertex is *reachable from every other*, and it is called
  *strong connectivity*; it is not the same property, and a directed path is not
  strongly connected. Part I #part-ref(<co1>, [Chapter 1]) and #part-ref(<co7>, [Chapter 7]) treat the directed case, and their argument differs
  at exactly that point: the finite models there have to be directed cycles rather than
  paths. The undirected argument above is MLC Exercise 5.5.1 and is sound as it stands.
] <ch01-ex-connected>

Higher-order logic adds quantifiers over relations on relations, functions, and
functionals; simple type theory unifies these infinitely many sorts in a single typed
syntax.

#recall("Simple types and typing")[
  By #part-ref(<ch07-def-simple-types>, [Part III's definition of simple types]) and
  #part-ref(<ch07-def-typing>, [the simply typed $lambda$-calculus typing rules]), simple types are
  generated from base types by $sigma -> tau$, and terms are built from variables and
  constants by typed application and $lambda$-abstraction.
]

#definition("Higher-order logic in simple type theory")[
  Specialize simple type theory to a set of base types containing at least $iota$
  (individuals) and $o$ (propositions), and take _formulas_ to be terms of type $o$.
  Propositional connectives are constants of types such as $o -> o -> o$, the quantifier
  $forall_sigma$ is a constant of type $(sigma -> o) -> o$ for each type $sigma$, and
  equality at type $sigma$ is definable by Leibniz abstraction.
] <ch01-def-simple-types>

In @ch01-def-simple-types, comprehension becomes a
theorem of $lambda$-abstraction rather than an axiom schema: the relation defined by $A(x)$
is denoted by $lambda x, A$, and $beta$-reduction yields $(lambda x, A) t = A[t\/x]$
(MLC #("\u{00A7}")17.1). Moving from relation variables to a typed $lambda$-calculus with proposition
type $o$ permits quantification over arbitrary finite-type objects at the cost of a
richer model theory. The three logics sit in strict inclusions:

+ _First-order inside second-order._ Every first-order formula is a second-order formula
  with no relation variables, and every first-order structure expands to a second-order
  structure by taking the relation sorts to range over all relations on the universe.
  What second-order logic adds is quantification over relations, and hence the ability
  to say "there exists a set with property ...".
+ _Second-order inside higher-order._ Encode an $n$-ary relation as an object of type
  $iota -> dots -> iota -> o$, and an $n$-ary relation variable as a variable of that
  type. Application becomes typed application, comprehension becomes $lambda$-abstraction, and
  extensionality becomes function extensionality. What higher-order logic adds is
  quantification over all types built from $iota$ and $o$ by $->$, and hence over sets
  of sets of individuals, functionals, and so on.
+ _Metatheoretic cost._ Each strict increase in quantifier order---from individuals to
  relations on individuals to arbitrary finite types---gains expressive power at the cost
  of losing completeness and compactness under full semantics.

== Expressive Power and Its Limits

Completeness and compactness constrain what first-order logic can define, whereas full
second-order logic gains definability by sacrificing both (compare Part I
#part-ref(<co1>, [Chapter 1]) and #part-ref(<co7>, [Chapter 7])).

Isomorphism and *elementary equivalence* come apart for infinite structures. Two
structures are isomorphic if a bijection between their universes preserves all
operations and relations, and *elementarily equivalent* if they satisfy the same
first-order sentences. Isomorphism implies elementary equivalence, but the converse
fails: a complete first-order theory fixes its models only up to elementary
equivalence, never up to isomorphism once an infinite model exists.

#theorem("First-order logic cannot characterize the natural numbers up to isomorphism")[
  There is no satisfiable set $T$ of first-order sentences in the language of arithmetic
  all of whose models are isomorphic to $NN = (NN, 0, s, +, dot, <)$.
] <ch01-thm-no-categoricity>

#proof-sketch[
  Suppose $T$ is a satisfiable set whose models are all isomorphic to $NN$. By invariance
  under isomorphism, $NN models T$. Let $c$ be a new constant symbol. Consider
  $T' = T union {0 < c, s(0) < c, s(s(0)) < c, dots}$. Every finite subset of $T'$ is
  satisfied by $NN$ with $c$ interpreted as a sufficiently large numeral, so by the
  compactness theorem (MLC Theorem 5.5.2, proved in @co8) $T'$ has a model $M$.
  In $M$ the element interpreting $c$ is larger than every numeral, so $M$ is not
  isomorphic to $NN$. This contradicts the assumption on $T$.
]

@ch01-thm-no-categoricity rules out characterizing the *isomorphism type* of $NN$, not
its elementary equivalence class: $"Th"(NN)$ fixes its models up to elementary
equivalence by definition, yet any consistent first-order theory in a countable
language with an infinite model has models of every infinite cardinality---and more
generally, in an arbitrary language $L$, models of every cardinality
$kappa >= max(|L|, aleph_0)$---and therefore cannot be categorical (MLC Corollary 5.5.5;
for countable $L$, downward L#("\u{00F6}")wenheim--Skolem below yields countable elementary
submodels, whereas for an arbitrary language $L$ and $kappa >= max(|L|, aleph_0)$,
adjoining $kappa$ new distinct constants and applying compactness produces a model of
cardinality *at least* $kappa$, and applying the general-cardinality downward
L#("\u{00F6}")wenheim--Skolem theorem in that expanded language to an elementary submodel
containing those constants brings the size down to *exactly* $kappa$).
The compactness construction above builds a *nonstandard model* of
$"Th"(NN)$ containing an element above every numeral (MLC Theorem 5.5.8; distinct from
MLC Theorem 5.5.6 on non-definability of well-foundedness). Compactness likewise shows
that first-order logic cannot define finiteness (@ch01-thm-finiteness).

#theorem("Tarski-Vaught criterion")[
  Let $A$ be a substructure of an $L$-structure $M$. Then $A$ is an
  elementary substructure of $M$ if and only if, for every formula
  $phi(x,a_1,...,a_n)$ and parameters $a_1,...,a_n in A$:
  $ (M models exists x, phi(x,a_1,...,a_n)) \
      -> (exists a in A, M models phi(a,a_1,...,a_n)). $
] <ch03-thm-tarski-vaught>

#proof-sketch[
  If $A$ is elementary in $M$, an existential formula with parameters in $A$
  that holds in $M$ also holds in $A$, and so has a witness there. Conversely,
  induction on formulas shows that the criterion makes $A$ and $M$ agree on
  every formula with parameters in $A$: atomic formulas are preserved by
  substructure, connectives are immediate, and the existential step is exactly
  the witness condition. The universal step follows by negation.
]

#theorem("Downward L\u{00F6}wenheim\u{2013}Skolem theorem")[
  Let $L$ be countable and $M$ an infinite $L$-structure with a well-orderable
  universe (as always in ZFC). Then $M$ has a countably infinite elementary
  substructure.
] <ch03-thm-downward-ls>

#proof-sketch[
  Fix a well-ordering of $|M|$, start with its first countably many elements
  $A_0$, and close them under the constants and functions of $L$. Given a
  countable substructure $A_n$, for every formula $phi(x,a_1,...,a_k)$ with
  parameters in $A_n$ that is realized in $M$, take its least witness in that
  well-order; let $A_(n+1)$ be the substructure generated by
  $A_n$ and all these witnesses. There are countably many formulas and finite
  parameter tuples, so each $A_n$ remains countable.

  Let $A=union_(n in NN) A_n$. It is countably infinite and is a substructure
  of $M$. Any finite tuple from $A$ lies in some $A_n$, and every existential
  formula over that tuple realized in $M$ received a witness at the next stage.
  The Tarski-Vaught criterion therefore gives that $A$ is elementary in $M$.
]

=== Second-order categoricity and Henkin semantics

#recall("Finiteness is not first-order definable")[
  By @ch04-cor-finiteness, no set of first-order sentences has the finite structures as
  its class of models (and no finite set of sentences defines the infinite structures).
] <ch01-thm-finiteness>

Both non-definability results are MLC Corollaries 5.5.4 and 5.5.5;
#part-ref(<ch01-exer-finiteness>, [Part I Chapter 7's finiteness exercise]) works through the details of the second one and asks which step
needs compactness.

Second-order logic reverses both negative results. In *full* second-order semantics the
relation variables range over all relations on the universe, so the induction axiom
becomes a single sentence and arithmetic becomes categorical.

#theorem("Second-order arithmetic is categorical")[
  Let $"PA"_2$ be the second-order theory with the usual axioms for $0, s, +, dot$ ---
  that $s$ is injective, that $0$ is not a value of $s$, and the recursive equations
  defining $+$ and $dot$ --- and with the single second-order induction axiom
  $ forall X, ((X(0) and forall x, (X(x) -> X(s(x)))) -> forall x, X(x)) $
  in place of a schema. Under full second-order semantics, any two models of $"PA"_2$
  are isomorphic.
] <ch01-thm-categoricity-sol>

#proof[
  The idea is to build the isomorphism's graph as the smallest relation $R subset.eq M times M'$ closed under the successor pairs, and then use full second-order induction in both models to verify that $R$ defines a bijection preserving $0, s, +$, and $dot$.

  Let $M = (M, 0, s, +, dot)$ and $M' = (M', 0', s', +', dot')$ be models of $"PA"_2$.
  Define $R$ to be the smallest subset of $M times M'$ containing $(0, 0')$ and closed
  under $(a, b) |-> (s a, s' b)$.

  _Every element of $M$ appears._ Let $S$ be the set of $a in M$ for which there exists
  $b in M'$ with $(a, b) in R$. Then $0 in S$, and if $a in S$ with $(a, b) in R$ then
  $(s a, s' b) in R$, so $s a in S$. The induction axiom in $M$, applied to the set $S$
  --- legitimate because the semantics is full and $S$ is an actual subset of $M$, not
  merely a definable one --- gives $S = M$.

  _Every element of $M'$ appears._ Let $S'$ be the set of $b in M'$ for which there
  exists $a in M$ with $(a, b) in R$. It contains $0'$, and if $b in S'$ with
  $(a, b) in R$ then $(s a, s' b) in R$, so $s' b in S'$. The induction axiom in $M'$
  gives $S' = M'$.

  _$R$ is the graph of a bijection._ Let $G$ be the set of $a in M$ for which there is
  exactly one $b in M'$ with $(a, b) in R$. By minimality, $R$
  consists exactly of the finite iterates of $(a, b) |-> (s a, s' b)$ starting at
  $(0, 0')$: these iterates form a closed set containing $(0, 0')$, and every closed set
  containing $(0, 0')$ contains them. Since $0$ is not a successor, the only pair in $R$
  with first coordinate $0$ is $(0, 0')$, so $0 in G$.

  Suppose $a in G$ has unique partner $b$. Closure gives $(s a, s' b) in R$. If
  $(s a, c) in R$, then it is not the base pair, so by the minimal-closure description it
  has the form $(s d, s' e)$ for some $(d, e) in R$. Since $s$ is injective,
  $s d = s a$ implies $d = a$; uniqueness of $a$'s partner gives $e = b$, and hence
  $c = s' b$. Thus $s a$ has exactly one partner, so $s(G) subset.eq G$. By the induction
  axiom in $M$, $G = M$. Therefore $R$ is the graph of a total function $i : M -> M'$.

  Applying the same argument to the converse relation $R^(-1)$, with the roles exchanged
  and using injectivity of $s'$ in $M'$, shows that each $b' in M'$ has a unique partner
  in $M$ in $R^(-1)$; hence $i$ is injective. The preceding surjectivity argument shows
  that $i$ is surjective as well, so $i$ is a bijection.

  _$i$ is an isomorphism._ By construction $(0, 0') in R$, so $i(0) = 0'$, and
  $(s a, s' (i a)) in R$ gives $i(s a) = s' (i a)$.

  For $+$, let $C$ be the set of second arguments $c in M$ for which
  $i(a + c) = i(a) +' i(c)$ for every $a in M$. It contains $0$, since for every $a$,
  $i(a + 0) = i(a) = i(a) +' 0'$. If $c in C$, then for every $a$,
  $
    i(a + s c)
    &= i(s(a + c)) \
    &= s' i(a + c) \
    &= s'(i(a) +' i(c)) \
    &= i(a) +' s'(i(c)) \
    &= i(a) +' i(s c),
  $
  using the right-recursive clauses for $+$ in both models, preservation of $s$, and the
  induction hypothesis. Thus $s c in C$, and the induction axiom in $M$ gives $C = M$.
  Hence $i$ preserves $+$.

  For $dot$, let $D$ be the set of second arguments $c in M$ for which
  $i(a dot c) = i(a) dot' i(c)$ for every $a in M$. It contains $0$, since
  $i(a dot 0) = i(0) = 0' = i(a) dot' 0'$. If $c in D$, then for every $a$,
  $
    i(a dot s c)
    &= i((a dot c) + a) \
    &= i(a dot c) +' i(a) \
    &= (i(a) dot' i(c)) +' i(a) \
    &= i(a) dot' s'(i(c)) \
    &= i(a) dot' i(s c),
  $
  using the right-recursive clauses for $dot$ in both models, preservation of $+$ and $s$,
  and the induction hypothesis. Thus $s c in D$, and induction in $M$ gives $D = M$.
  Hence $i$ preserves $dot$, so it preserves $0$, $s$, $+$ and $dot$ and is an
  isomorphism. Therefore $"PA"_2$ is categorical.
]

The proof uses the induction axiom six times: twice to show that every element on both
sides appears in $R$, twice to establish that $R$ and $R^(-1)$ are graphs of functions,
and once each to prove preservation of $+$ and $dot$. In every instance, induction is
applied to an arbitrary subset of the relevant universe; for the operation clauses, the
induction sets are the second arguments for which preservation holds uniformly for every
first argument. This is
exactly the step with no first-order counterpart. Replace
the single axiom by the first-order induction *schema*, one instance per formula of the
language, and the instances then range only over the subsets that some formula with
parameters happens to define. The set of elements reached from $0$ by finitely many
successors need not be one of them, and in a nonstandard model it is not.

That gap is what compactness exploits in @ch01-thm-no-categoricity: adjoining a
constant $c$ with $c != s^n (0)$ for all $n$ yields a nonstandard model of $"Th"(NN)$
satisfying every instance of the first-order induction schema yet not isomorphic to
$NN$ (MLC Theorem 5.5.8; @ch01-exer-categoricity below develops an alternative direct proof from $NN$ and identifies the step without a first-order counterpart).

Completeness fails for full second-order
semantics: by MLC Theorem 15.2.6 the set of valid sentences of pure second-order logic
is not computably enumerable, and in fact not arithmetically definable, so there is no
*sound*, complete proof system for full second-order logic whose proofs are effectively
enumerable (without soundness, a trivial system accepting every formula as a one-line
proof would be computable and complete, as noted in @co8). What survives is Henkin
semantics, in which each $n$-ary relation sort ranges over a designated nonempty
family $D_n subset.eq cal(P)(|M|^n)$ that is closed under definability by second-order
formulas with parameters---so every instance of the comprehension schema of
@ch01-def-second-order holds---and satisfies the extensionality axiom; second-order logic
with Henkin semantics is sound and complete for this class of models (MLC Theorem
15.2.1). The choice between the two semantics is therefore a choice of what one wants
from the logic: full semantics for expressive strength, Henkin semantics for a
well-behaved proof theory.

#remark("Which logic for which purpose")[
  No single logic combines full second-order categoricity with a sound, complete,
  effectively enumerable proof system. For any first-order language equipped with an
  effective syntax encoding, first-order logic retains completeness, compactness, and
  computably enumerable validities (in an uncountable language, by contrast---for instance
  one with uncountably many constants $c$ yielding $c = c$, or uncountably many unary
  predicates $P_i$ yielding $forall x, (P_i (x) -> P_i (x))$---the validities are uncountable
  and cannot be enumerated); full second-order logic
  characterizes structures such as $NN$ up to isomorphism at the expense of any sound
  and complete computable proof system; and higher-order logic (simple type theory)
  quantifies over arbitrary finite-type functions and relations, leading directly to
  the dependent type theories of later notes.
]

== Three Satisfaction Judgments

The three satisfaction judgments differ in what they quantify over: a single structure,
the models of a theory, or every structure of the signature.

#key-idea[
  $M models phi$ is a statement about one structure. $T models phi$ is a statement about
  all structures that happen to satisfy $T$. $models phi$ is a statement about every
  structure whatsoever. Logically, $T models phi$ and $models phi$ are universally
  quantified statements; $M models phi$ is not.
]

The relations between them are one-way in each case:

+ If $models phi$ then $T models phi$ for every $T$, and $M models phi$ for every $M$.
  This is the only implication that holds in general.
+ $T models phi$ and $M models T$ together give $M models phi$. Without the second
  hypothesis nothing follows: a structure that is not a model of $T$ may fail $phi$
  even though $T models phi$.
+ $M models phi$ for a single $M$ implies neither $T models phi$ nor $models phi$; it
  only witnesses satisfiability of $phi$.
+ None of the three implies another in the reverse direction: the examples below show a
  consequence that is not valid, a truth in a structure that is not valid, and a
  consequence that holds of a theory without holding of every structure.

#example("Exactly one holds: a consequence that is not valid")[
  Take $T = {forall x, exists y, (y < x)}$ and
  $phi = exists y, exists x, (y < x)$. Then $T models phi$: in any model of $T$ choose
  an element $x$, and then an element $y$ below it. But $models phi$ fails, since the
  one-element structure with $<$ empty satisfies $not phi$. For that structure $M$ we
  have $M models phi$ false and $M models T$ false, so exactly one of the three
  judgments holds, namely $T models phi$. Note that the failure of $M models phi$ is
  explained by the failure of $M models T$; this is the content of the second point
  above.
] <ch02-ex-three-one>

#example("Exactly one holds: a truth in a structure that is not valid")[
  Take $M = (ZZ, <)$ and $phi = forall x, exists y, (y < x)$. Then $M models phi$,
  because every integer has a smaller integer. But $models phi$ fails, since
  $(NN, <)$ does not satisfy $phi$. And $T models phi$ fails for $T$ empty, since $T
  models phi$ would coincide with $models phi$. Here exactly one of the three
  judgments holds, namely $M models phi$.
] <ch02-ex-three-two>

#example("Two hold, one fails: a theory that fixes the judgment")[
  Take $T = {exists y, forall x, (y <= x)}$, the sentence saying that there is a least
  element, and $phi = exists y, forall x, (y <= x)$. Then $T models phi$ trivially, and
  every model $M$ of $T$ satisfies $phi$. But $models phi$ fails, since $(ZZ, <)$ has no
  least element. So $T models phi$ and $M models phi$ hold for every model of $T$,
  while $models phi$ fails: two of the three hold and one fails. This is the typical
  situation in mathematics: a theorem is a consequence of the axioms of a theory, true
  in all its models, and not true everywhere.
] <ch02-ex-three-three>

The notes' Lean module checks the first example and its failure, in the propositional
setting, where the theory is the pair of formulas ${P -> Q, P}$ and the conclusion is
$Q$. The region below also records the failure of consequence for ${P}$ and $Q$, and a
failure of validity.

#lean-source("/lean/Foundations/FormalLanguages.lean", "ch02-models")
#lean-snippet("/lean/Foundations/FormalLanguages.lean", "ch02-models")

The declaration `Models` is the formal counterpart of $T models phi$, with a theory
represented as a predicate on formulas rather than as a set; `Valid` is the counterpart
of $models phi$. `models_modus_ponens` is the checked example; `p_not_models_q` and
`not_valid_converse` are the two failures. The propositional setting keeps the code
small while preserving the logical shape: a valuation is the propositional analogue of
an assignment, and the clause for $->$ is where the two-element truth-value set enters.

#remark("Notation")[
  The symbol $models$ is overloaded across $M models phi$, $T models phi$, and
  $models phi$, with the left-hand side fixing what is quantified over. For open
  formulas an explicit assignment is written as $M models_sigma A$; writing $M models T$
  for a set $T$ of sentences abbreviates $M models phi$ for every $phi in T$.
]

== Classical and Intuitionistic Semantics

Everything above is classical: truth in a structure, with a two-valued metatheory. The
intuitionistic reading starts from a different question. It does not ask when a formula
is true, but what counts as a *proof* of it, and it takes the proof conditions as the
definition of meaning.

#definition("The BHK reading")[
  The Brouwer--Heyting--Kolmogorov reading assigns to each formula a set of proofs:
  + a proof of $A and B$ is a pair consisting of a proof of $A$ and a proof of $B$;
  + a proof of $A or B$ is a proof of $A$ or a proof of $B$, together with an indication
    of which;
  + a proof of $A -> B$ is a construction that turns any proof of $A$ into a proof of
    $B$;
  + a proof of $forall x, A$ is a construction that, given an object $a$, produces a
    proof of $A[a\/x]$;
  + a proof of $exists x, A$ is an object $a$ together with a proof of $A[a\/x]$;
  + there is no proof of $bot$.

  A formula is _intuitionistically valid_ if it has a proof under every instance of these
  clauses, that is, if it is derivable in intuitionistic predicate logic.
] <ch02-def-bhk>

The BHK reading is not a mathematical semantics in the same sense as structures: it
explains the connectives by their proof conditions rather than by truth values. Two
mathematical semantics make the reading precise. The algebraic one interprets formulas
in a Heyting algebra, a bounded lattice with relative pseudocomplements in which
$and$, $or$, $->$ are meet, join and relative pseudocomplement; Boolean algebras are
the special case in which every element has a complement, and they interpret classical
logic (MLC #("\u{00A7}")3.2, Definition 3.2.2, and #("\u{00A7}")3.4). The relational one interprets formulas at
the nodes of a partial order, with a monotone assignment of truth values.

#definition("Kripke model and forcing")[
  A _Kripke model_ for propositional intuitionistic logic is a triple
  $(K, <=, v)$ where $(K, <=)$ is a partial order and $v$ assigns a truth value $v_alpha
  (P) in BB$ to each node $alpha$ and each propositional variable $P$, subject to
  monotonicity: if $beta <= alpha$ and $v_alpha (P) = top$, then $v_beta (P) = top$. We
  write $alpha forces P$ for $v_alpha (P) = top$ and extend forcing to all formulas by
  recursion:
  + $alpha forces A and B$ iff $alpha forces A$ and $alpha forces B$;
  + $alpha forces A or B$ iff $alpha forces A$ or $alpha forces B$;
  + $alpha forces A -> B$ iff for every $beta <= alpha$, if $beta forces A$ then
    $beta forces B$;
  + $alpha forces bot$ never holds; hence $alpha forces not A$ iff for no $beta <=
    alpha$ does $beta forces A$.

  A formula is _valid in the Kripke model_ if it is forced at every node; it is
  _Kripke-valid_ if it is valid in every Kripke model.
] <ch02-def-kripke>

The definition of forcing is MLC Definition 3.3.2, and the monotonicity requirement on
$v$ is Definition 3.3.1. The following lemma is the reason the requirement is stated on
variables rather than on all formulas.

#lemma("Monotonicity of forcing")[
  If $alpha forces A$ and $beta <= alpha$, then $beta forces A$.
] <ch02-lem-monotonicity>

#proof[
  Induct on $A$. For a variable the claim is the monotonicity built into the Kripke
  model; for $bot$ there is nothing to prove. For $and$ and $or$ the claim follows from
  the induction hypothesis applied to the components. For $A -> B$: suppose
  $alpha forces A -> B$ and $beta <= alpha$. To show $beta forces A -> B$, let
  $gamma <= beta$ and suppose $gamma forces A$. Then $gamma <= alpha$, so by the
  definition of forcing at $alpha$ we get $gamma forces B$. Hence $beta forces A -> B$.
]

Kripke forcing separates classical tautologies from intuitionistic validity:

#proposition("Excluded middle is not intuitionistically valid")[
  The formula $P or not P$ is not forced at every node of every Kripke model. Hence it
  is not intuitionistically valid, although it is classically valid.
] <ch02-prop-lem-fails>

#proof[
  Take $K = {alpha, beta}$ with $beta <= alpha$ and no other comparabilities, and let
  $v_alpha (P) = bot$, $v_beta (P) = top$; monotonicity holds because $beta <= alpha$
  and the only true value is at $beta$. At $alpha$ the variable $P$ is not forced. Nor
  is $not P$ forced at $alpha$: $not P$ would require that no node below $alpha$ forces
  $P$, but $beta <= alpha$ and $beta forces P$. Hence $alpha$ forces neither $P$ nor
  $not P$, so it does not force $P or not P$.
]

The same two-node model shows that double-negation elimination fails: at $alpha$ the
formula $not not P$ is forced, because no node below $alpha$ forces $not P$, while $P$
is not forced. So neither $P or not P$ nor $not not P -> P$ is intuitionistically valid,
although both are classically valid.

#example("Classically valid, intuitionistically invalid")[
  Let $P$ be "the Riemann hypothesis holds". Classically, $P or not P$ is a theorem:
  the truth value of $P$ is determined, even if we do not know it. Intuitionistically,
  asserting $P or not P$ would amount to having either a proof of $P$ or a proof that
  $P$ leads to contradiction, and no such thing is available. The Kripke model above is
  the formal counterpart of this epistemic situation: it describes two states of
  information, one in which $P$ has been established and one in which it has not, with
  the second refining the first.
] <ch02-ex-classical-intuitionistic>

The semantic difference has a precise algebraic formulation. Soundness of classical
logic for Boolean-valued semantics and of intuitionistic logic for Heyting-valued
semantics are proved by induction on derivations; completeness, proved in @co8,
goes the other way and requires a suitable Lindenbaum algebra. Since every Boolean
algebra is a Heyting algebra, every formula valid in all Heyting algebras is valid in
all Boolean algebras: intuitionistic validity is contained in classical validity, and
the examples above show the containment is strict.

#reference-note[
  MLC #("\u{00A7}")3.2 constructs the Tarski--Lindenbaum Boolean algebra and proves completeness for
  classical propositional logic, and #("\u{00A7}")3.3--#("\u{00A7}")3.4 do the same for intuitionistic logic with
  Kripke and Heyting semantics. For first-order logic the corresponding semantics and
  soundness results are in MLC #("\u{00A7}")5.1 (classical), #("\u{00A7}")5.2 (equational and quantifier-free),
  #("\u{00A7}")5.3 (intuitionistic, with Kripke models carrying domains) and #("\u{00A7}")5.4 (algebraic). The
  notes state the soundness direction only; the completeness theorems are the subject of
  @co8.
]

== Exercises

#exercise("Categoricity, and where first order fails")[
  Let $"PA"_2$ be the second-order axiomatization of arithmetic of
  @ch01-thm-categoricity-sol, with induction as a single second-order axiom, and
  let $M = (|M|, 0^M, s^M, +^M, dot^M)$ be a *full* second-order model of it.
  Whereas @ch01-thm-categoricity-sol builds an isomorphism between two arbitrary
  models via a closed relation, this exercise builds the isomorphism directly from
  $NN$:

  (a) Show that every element of $M$ is $(s^M)^n (0^M)$ for some $n in NN$. Say
  exactly where the fullness of the semantics is used.

  (b) Show that $n |-> (s^M)^n (0^M)$ is a bijection from $NN$ onto $|M|$
  preserving $0$ and $s$, and explain why the recursive equations for $+$ and
  $dot$ force it to preserve them too. Conclude that $"PA"_2$ is categorical.

  (c) Identify the step with no first-order counterpart, and cite the MLC theorem
  exhibiting a first-order model of the first-order axioms that is not isomorphic
  to $NN$. Be precise about what first-order logic can and cannot do here: it
  cannot characterize $NN$ up to *isomorphism*, but the complete first-order
  theory $"Th"(NN)$ does characterize structures up to *elementary equivalence*,
  and the nonstandard model is the witness that the two notions come apart
  (MLC Theorem 5.5.8).
] <ch01-exer-categoricity>

#exercise("Kripke countermodels")[
  (a) Give a Kripke model with a node that forces neither $P -> Q$ nor $Q -> P$, and
  explain why this shows that $(P -> Q) or (Q -> P)$ is not intuitionistically valid
  although it is classically valid.
  (b) Show that $not not (P or not P)$ is forced at every node of every Kripke model.
  Conclude that double negation does not restore excluded middle uniformly: the double
  negation of an instance of $P or not P$ is intuitionistically provable, while
  $not not P -> P$ is not (as the two-node model of @ch02-prop-lem-fails shows).
] <ch02-exer-kripke>

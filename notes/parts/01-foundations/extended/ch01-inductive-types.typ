#import "/notes/common/template.typ": (
  definition, theorem, proposition, lemma, corollary, example, exercise,
  remark, key-idea, recall, proof, proof-sketch, reference-note, solution,
  lean-source,
)
#import "/notes/parts/01-foundations/lib.typ": reading-guide
#import "/notes/common/lean.typ": lean-snippet
#import "/notes/common/tables.typ": data-table
#import "/notes/common/references.typ": part-ref

= Inductive Types and Mathematical Structures <ch08>

Syntax, formal derivations, and transitive closures in Core Part I all take the
least set closed under a family of rules. Yet an inductively defined _set_ (a
subset of a pre-existing universe) yields induction without in general supporting
recursion, because distinct derivations can produce the same element. An
inductive _type_ instead generates its elements freely from constructors; that
freeness yields no confusion, unifies the recursor and the induction principle
into a single eliminator, and turns structural recursion, well-founded
recursion, quotients, and algebraic structures into uniform constructions.

The closing comparison (@ch08-sec-comparison) separates four formalizations of
induction on $NN$ --- first-order Peano arithmetic, full second-order arithmetic,
the dependent type-theoretic recursor, and set-theoretic $omega$ --- along the
trade-off between categoricity and effective completeness.

== Reading Guide

#reading-guide((
  ("Inductively defined sets", "\u{00A7}1.2", "\u{00A7}2.3", "\u{00A7}7.3"),
  ("Structural recursion", "\u{00A7}1.5; \u{00A7}8.4", "\u{00A7}2.3", "\u{00A7}8.3\u{2013}8.4"),
  ("Well-founded recursion", "\u{00A7}8.5", "\u{00A7}2.3", "\u{00A7}8.5"),
  ("Inductive types and recursors", "\u{00A7}17.6", "\u{00A7}18.4", "\u{00A7}7.1\u{2013}7.5"),
  ("Induction in Lean", "\u{2014}", "\u{00A7}13.2", "\u{00A7}7.6, \u{00A7}8.3"),
  ("Structures and classes", "\u{00A7}17.6\u{2013}17.7", "\u{2014}", "\u{00A7}9.1\u{2013}9.3, \u{00A7}10.8"),
  ("Quotients", "\u{2014}", "\u{2014}", "\u{00A7}12.4"),
))

Two topics are developed here rather than in a single cited section. The
four-way comparison of induction principles --- first-order schema, second-order
axiom, type-theoretic recursor, and the set-theoretic intersection construction ---
is assembled from MLC #("\u{00A7}")1.2, #("\u{00A7}")8.4--8.5, and #("\u{00A7}")17.6 but is stated as a comparison
only in @ch08-sec-comparison. The quotient lift principle is presented as a
well-definedness obligation for a function defined on classes; TPIL #("\u{00A7}")12.4 gives
the same construction in a proof-assistant setting, and the presentation here
emphasizes the obligation rather than the tactic script.

== Inductively Defined Sets

Core @co5-sec-inductive-sets defines a rule-generated set top-down as the
intersection of all closed subsets of $U$, without bounding premise sizes. When
every rule has finitely many premises, @ch08-prop-derivable below matches that
top-down intersection with a bottom-up witness: finite formation sequences.

#remark("Rules and closure")[
  The rule-generated set is the intersection of the $R$-closed subsets of $U$, as
  defined in @co5-def-inductive-set. This is the construction used for the finite
  formation-sequence results below.
] <ch08-def-inductive-set>

#remark("The generated set is the least closed set")[
  The generated set is $R$-closed and contained in every $R$-closed set; see
  @co5-thm-least-closed (with @co5-def-inductive-set and @co5-thm-generated-induction).
] <ch08-prop-least-fixed>

#remark("Induction on a generated set")[
  For properties closed under the generating rules, use
  @co5-thm-generated-induction.
] <ch08-thm-generated-induction>

When all rules are finite, membership in $A$ has a finitary witness.

#definition("Derivation")[
  Assume every rule in $R$ is finite, that is, $S$ is finite for every
  $(S, a) in R$. A _formation sequence_ is a finite list $a_0, a_1, dots,
  a_(n-1)$ of elements of $U$ such that for each $i$ there is a rule
  $(S, a_i) in R$ with $S subset.eq \{a_0, dots, a_(i-1)\}$. An element $a$ is
  _derivable_ if some formation sequence contains $a$.
] <ch08-def-derivation>

#proposition("Derivability characterizes the generated set")[
  If every rule in $R$ is finite, then $A$ is the set of derivable elements of
  $U$.
] <ch08-prop-derivable>

#proof-sketch[
  One inclusion is proved by induction on formation sequences: if $a_0, dots,
  a_(n-1)$ is a formation sequence, then $a_i in A$ for every $i$, by ordinary
  induction on $i$, using that $A$ is closed under $R$. For the other inclusion,
  let $(S, a) in R$ with $S subset.eq A$. By the induction hypothesis of
  @ch08-thm-generated-induction each $b in S$ has a formation sequence;
  concatenating these finitely many sequences and appending $a$ gives a
  formation sequence for $a$. The concatenation is where finiteness of $S$ is
  used.
]

#recall("The even numbers")[
  By @co5-ex-generated-sets (1), the rules $(emptyset, 0)$ and $(\{n\}, n + 2)$ on
  $NN$ generate the even numbers, with rule induction yielding $P(0)$ and
  $P(n) -> P(n + 2) => forall n in A, P(n)$. The Lean module encodes this as the
  inductive proposition `Even`, with constructors `Even.zero` and `Even.add_two`; its
  elimination principle is used to prove `Even.add` and the characterization
  `Even n <-> exists  k, n = 2 * k`.
] <ch08-ex-even>

#recall("Provable formulas")[
  By @co5-ex-generated-sets (3), taking rules $(emptyset, phi)$ for axiom instances
  and $(\{phi, phi -> psi\}, psi)$ for modus ponens generates the theorems of a
  Hilbert system, and rule induction yields structural proof by induction on derivations.
]

#recall("Transitive closure")[
  By @co5-ex-generated-sets (2), the rules $(emptyset, (a, b))$ for $r(a, b)$ and
  $(\{(a, b), (b, c)\}, (a, c))$ on $A times A$ generate the least transitive relation
  containing $r$. Adding reflexivity rules $(emptyset, (a, a))$ produces the
  reflexive transitive closure, which is the relation `Star` of the Lean module.
]

Closure under $R$ alone does not support induction: a strictly larger $R$-closed
set can satisfy every induction step for a predicate that fails on its extra
elements.

#example("Closed but not generated")[
  Take the same $U$ and $R$ as in @ch08-ex-even. The generated set is the set of even
  numbers. The whole of $NN$ is also closed under $R$: it contains $0$ and is closed
  under adding $2$. But the property "$n$ is even" holds of $0$ and is preserved by adding
  $2$, and it fails at $1 in NN$. So the induction step of
  @ch08-thm-generated-induction is satisfied by the property relative to the
  closed set $NN$, while the conclusion is false. The leastness clause is what
  rules this out.
] <ch08-ex-closed-not-generated>

#key-idea[
  An inductively defined set is the least fixed point of a monotone operator. Put
  $
    Phi(B) = \{a in U | "there is" S subset.eq B "with" (S, a) in R\}.
  $
  Then $Phi$
  is monotone, $Phi(A) = A$, and $A subset.eq B$ for every $B$ with
  $Phi(B) = B$. This is the content of @ch08-prop-least-fixed, and it explains
  both the strength and the weakness of the definition: $A$ is characterized by
  a condition that quantifies over all subsets of $U$, including $A$ itself.
  Such a definition is _impredicative_. The type-theoretic account in the next
  section replaces the quantifier over subsets by a primitive elimination rule.
]

#reference-note[
  MLC #("\u{00A7}")1.2 develops the same construction, with Proposition 1.2.1 for leastness,
  Proposition 1.2.4 for formation sequences, and Exercise 1.2.2 for the general
  least-fixed-point theorem for monotone operators on a complete lattice (the
  Knaster--Tarski theorem). The transfinite bottom-up iteration is MLC
  Exercise 1.2.3.
]

== From Inductive Sets to Inductive Types

The set-theoretic construction has a defect from the point of view of a
foundation: the generated set is carved out of an ambient universe, and its
induction principle is a theorem about all subsets of that universe. In dependent
type theory one instead postulates the generated structure directly, as a type
with constructors and an elimination rule.

#definition("Constructor signature and inductive type")[
  For the simple _data types_ considered here, a constructor signature consists
  of a type $I$ and finitely many constructors, each with a finite list of
  argument types and result type $I$. Each argument type is either $I$ itself
  (a direct recursive argument) or a parameter type independent of $I$. This is
  a special case of strict positivity; for example, $((A -> I) -> I)$ is also
  an allowed constructor type when $A$ is independent of $I$. In the simple
  data case there are no equations identifying different constructor forms.
] <ch08-def-inductive-type>

For example, `Nat` has constructors `Nat.zero : Nat` and
`Nat.succ : Nat -> Nat`; `List alpha` has `List.nil` and `List.cons`; and the type
`Tree alpha` of the Lean module has `Tree.leaf` and
`Tree.node : Tree alpha -> alpha -> Tree alpha`. An inductive declaration may
also land in `Prop`, as `Even` and `Star` do. This is outside the data-type
no-confusion and elimination statements below: proof irrelevance can equate
proofs constructed by distinct constructors.

#definition("No confusion")[
  The constructors of a simple inductive data type satisfy _no confusion_: they are
  injective, $c_i (a_1, dots, a_(k_i)) = c_i (b_1, dots, b_(k_i))$ implies
  $a_j = b_j$ for all $j$; they are disjoint, $c_i (a_1, dots) = c_j (b_1, dots)$
  is impossible for $i != j$; and every element of the type is a constructor
  application.
] <ch08-def-no-confusion>

#proposition("Constructors are injective and disjoint")[
  Let $I$ be a simple inductive data type with constructors $c_0 : I$ and
  $c_1 : I -> I$. Then $c_0 != c_1(t)$ for every $t$, and $c_1(s)=c_1(t)$
  implies $s=t$.
] <ch08-prop-no-confusion>

#proof[
  Define $b : I -> "Bool"$ by the recursor, with $b (c_0) = "true"$ and
  $b (c_1 (t)) = "false"$, using any fixed Boolean value on other constructors. The computation rules of the recursor hold
  definitionally, so if $c_0 = c_1 (t)$ then $"true" = b (c_0) = b (c_1 (t)) =
  "false"$, which is absurd by no confusion for `Bool`. For injectivity, define
  $p : I -> I$ by the recursor, with $p(c_1(t))=t$ and $p$ equal to $c_0$ in all other branches; from
  $c_1 (s) = c_1 (t)$ we get $s = p (c_1 (s)) = p (c_1 (t)) = t$. For a general
  signature one uses one such discriminator or projection for each constructor.
]

The general phenomenon behind the last proof is that the constructors are _free_:
the type contains nothing except what the constructors put there, and the only
equations between constructor expressions are those forced by their arguments.
This property is equivalent to an initiality statement.

#definition("Algebra and initiality")[
  Fix a constructor signature with type former $I$. An _algebra_ for the
  signature is a type $X$ together with, for each constructor $c_i$, an operation
  on $X$ of the same arity and with the same recursive pattern. A _homomorphism_
  from an algebra $X$ to an algebra $Y$ is a function $h : X -> Y$ commuting with
  all the operations. The algebra $I$ is _initial_ if for every algebra $X$ there
  is exactly one homomorphism $I -> X$.
] <ch08-def-initial-algebra>

#theorem("The recursor is initiality")[
  Let $I$ be a simple inductive data type as above. Then $I$ is initial among
  the algebras for its signature; the homomorphism into an algebra $X$ is the
  function defined by the recursor, and its uniqueness is the induction principle.
] <ch08-thm-recursor-initial>

#proof[
  Given an algebra $X$ with operations $op_i$, define $h:I -> X$ by the
  recursor. In the branch for $c_i$ apply $op_i$ to the original nonrecursive
  arguments and to the recursive results $h(a_j)$ in each recursive position.
  The computation rule says exactly that $h$ commutes with $c_i$.

  For uniqueness, let $h,h' : I -> X$ be homomorphisms. Prove $h(t)=h'(t)$
  by induction on $t$. At a constructor, the homomorphism equations express
  both sides by the same $op_i$ with the same nonrecursive arguments. The
  induction hypotheses identify the corresponding recursive arguments of
  $op_i$, so the two results agree. Function extensionality gives $h=h'$.
]

#remark("What an inductive set is not")[
  An inductive set is a subset $A$ of a pre-existing universe: its elements exist
  before the definition, membership is a predicate, and the induction principle is
  a theorem about the least closed set. An inductive type is a new type: its
  elements are generated, the constructors are part of the data, equality is
  generated by the constructors, and elimination is a dependent rule. Three
  differences follow. First, recursion out of $I$ is possible because $I$ is
  free; a general inductive _subset_ need not support recursion, only the special
  presentations with unique readability do (the terms of a language, for
  instance). Second, $I$ is a type in a universe, so the construction is
  stratified; a subset is an element of a power set, and the definition of $A$
  quantifies over all subsets, which is impredicative. Third, inductive
  propositions generally eliminate only into propositions; Lean allows
  exceptions such as equality and falsity, but not an extraction of data
  from a proof of `Exists`.
]

== Constructors and Elimination Principles

#recall("Recursor and computation rules")[
  By #part-ref(<ch09-def-recursor>, [Part III's definition of the recursor]) and
  #part-ref(<ch09-prop-iota>, [the iota computation rule]), an inductive type $I$ with
  simple inductive data type $I$ with constructors $c_i$ as in @ch08-def-inductive-type carries a recursor
  $ "rec"_I : (M : I -> "Sort" u) -> (Pi_i "step"_i (M)) -> (t : I) -> M (t) $
  whose $i$-th branch $"step"_i (M)$ receives the constructor arguments $x_1, dots, x_(k_i)$
  together with $M (x_j)$ for each recursive argument $x_j$, and reduces definitionally
  on $c_i (a_1, dots, a_(k_i))$ to $"step"_i$ applied to those arguments and recursive
  calls $"rec"_I M "step" (a_j)$.
] <ch08-def-recursor>

#definition("Induction principle")[
  The _induction principle_ of $I$ is the recursor at a motive whose values are
  propositions, $M : I -> "Prop"$. In that case the conclusion $M (t)$ is a
  proposition, the induction hypotheses are proofs of $M (a_j)$, and the
  principle says: to prove $M (t)$ for every $t : I$, it suffices to prove
  $M (c_i (x_1, dots, x_(k_i)))$ for every constructor, assuming $M (x_j)$ for
  the recursive arguments.
] <ch08-def-induction-principle>

#recall("One eliminator, two readings")[
  By @co5-def-lean-inductive and #part-ref(<ch09-def-recursor>, [Part III's recursor]),
  a single eliminator serves as both induction and recursion: specializing the sort
  $u$ of the motive in @ch08-def-recursor to `Prop` gives the induction principle
  (@ch08-def-induction-principle), while allowing $M$ to vary over data type families
  recovers the dependent recursor, with no separate induction axiom.
]

Specializing the recursor of @ch08-def-recursor to `Nat` yields
$ "Nat.rec" : \{M : NN -> "Sort" u\} -> M 0 -> (Pi n, M n -> M (n + 1)) -> Pi n, M n $
with computation rules
$ "Nat.rec" M z s 0 equiv z, quad "Nat.rec" M z s (n + 1) equiv s n ("Nat.rec" M z s n) $

In Lean the two computation rules hold definitionally, so the equation
`sumTo (n + 1) = sumTo n + (n + 1)` for the function `sumTo` defined by `Nat.rec`
is `rfl`; the module records it as `sumTo_succ`. The same recursor, at a
propositional motive, is ordinary induction on the natural numbers.

For a binary tree, `Tree.rec` provides two recursive results at each node; the
Lean snippet below uses this single recursor both to define `size` (data motive)
and to prove `size_mirror` (propositional motive):

#lean-source("/lean/Foundations/InductionAndRecursion.lean", "ch08-recursor")
#lean-snippet("/lean/Foundations/InductionAndRecursion.lean", "ch08-recursor")

`Tree.rec` applied to a motive, a leaf case, and a node case produces a function;
`rec_size` shows that the function so defined is the pattern-matching `size`, and
`size_mirror` is a proof by structural induction, with the induction hypotheses
`ihl` and `ihr` given by the same recursor.

== Structural Induction and Structural Recursion

Structural recursion is recursion in which every recursive call is applied to a
proper sub-construction of the argument. The reason it terminates is that
sub-constructions are strictly smaller in a well-founded sense.

#definition("Immediate subterm and height")[
  Let $I$ be an inductive type. An element $s$ is an _immediate subterm_ of $t$
  if $t = c_i (dots, s, dots)$ with $s$ in a recursive argument position. The
  _subterm relation_ $s prec t$ is the transitive closure of the immediate-subterm
  relation. For the type `Tree alpha`, the _height_ is defined by
  $"height"("leaf") = 0$ and
  $
    "height"("node" l a r) = 1 + max ("height" l, "height" r).
  $
] <ch08-def-subterm>

#lemma("Height decreases along subterms")[
  If $s prec t$ then $"height"(s) < "height"(t)$.
] <ch08-lem-height-decrease>

#proof[
  It suffices to prove the claim for an immediate subterm, since $<$ on $NN$ is
  transitive and $prec$ is the transitive closure. If $s = l$ in
  $t = "node" l a r$, then
  $"height"(l) <= max ("height" l, "height" r) < 1 + max ("height" l,
  "height" r) = "height"(t)$, and similarly for $s = r$.
]

#theorem("The subterm relation is well-founded")[
  Every element of a simple inductive data type is accessible for $prec$. In
  particular, there is no infinite sequence $t_0 succ t_1 succ t_2 succ dots$.
] <ch08-thm-subterm-wf>

#proof-sketch[
  The type-theoretic proof is by the induction principle: $t$ is accessible if
  every immediate subterm is accessible, and the induction hypotheses give
  exactly that. For binary trees, independently, @ch08-lem-height-decrease makes
  any descending chain a strictly descending sequence of natural numbers. In
  classical set theory the converse implication, from no infinite descending
  chain to well-foundedness for arbitrary relations, follows from Dependent Choice.
]

The induction principle of @ch08-def-induction-principle is the structural
induction principle of @co5-def-structural-induction, and it coincides with
well-founded induction along $prec$. The induction hypotheses are available
exactly for the immediate subterms, and transitivity of $prec$ upgrades them to
all proper subterms; conversely, any well-founded induction along $prec$ may be
restricted to immediate subterms. This is why the recursor of the type, the
structural induction principle (@co5-def-structural-induction), and well-founded
induction along $prec$ are three descriptions of one rule.

In @co5-prop-mirror-size, the node case draws on both immediate-subterm
hypotheses provided by @co5-def-structural-induction, with commutativity of
addition reconciling the swapped children. The Lean module records this proof as
`Tree.size_mirror` inside the recursor snippet above; the tactic script
`simp only [mirror, size]` unfolds the two definitions on the node case, and
`rw` applies the two induction hypotheses.

#remark("Termination checking")[
  A proof assistant accepts a recursive definition when it can see that the
  recursive calls are on subterms; the check is syntactic, on the structure of
  the constructors, and the induction principle generated for the type is
  precisely the certificate that the recursion is well-founded. Definitions whose
  recursive calls are not on subterms are rejected unless the user supplies a
  termination measure and a proof that the measure decreases, as in the next
  section. The measure is then the bridge between the convenient syntax of
  recursion and the well-founded relation that justifies it.
]

== Mathematical Induction

Ordinary induction on $NN$ is the special case of the previous section in which
the type is `Nat`, whose constructors are `zero` and `succ`.

#recall("Ordinary induction on Nat")[
  Ordinary mathematical induction (@co5-thm-induction) is the `Nat` instance of
  structural induction (@co5-def-structural-induction): since `Nat` has constructors
  `zero : Nat` and `succ : Nat -> Nat`, the recursor's step has one recursive argument
  and one induction hypothesis ($P(n) -> P(n + 1)$). It therefore coincides
  definitionally with structural induction on `Nat`. It also gives the same
  induction principle as well-founded induction for the immediate-predecessor
  relation $n prec n+1$, though the corresponding recursors need not reduce alike.
] <ch08-prop-nat-induction>

Complete induction allows the proof of $P(n)$ to use every earlier value.

#remark("Complete induction")[
  Complete induction, also called strong induction, is the schema proved
  equivalent to ordinary induction in @co5-thm-strong-induction.
] <ch08-def-complete-induction>

#remark("Complete induction is derivable")[
  The derivation from ordinary induction is included in
  @co5-thm-strong-induction.
] <ch08-thm-complete-from-ordinary>

The Lean module uses complete induction twice. `Nat.strongRecOn` is the
course-of-values recursor, and the function `halves` is defined with it:
`halves n = n` for `n < 2`, and `halves n = halves (n / 2) + 1` otherwise. Since
`Nat.strongRecOn` is derived from well-founded recursion, it is marked
`noncomputable`: the definition does not reduce by computation, and its defining
equation is recovered as the theorem `halves_eq`, obtained from
`Nat.strongRecOn_eq`. The lemma `halves_le : halves n <= n` is then proved by
strong induction, which is the proof principle matching the definition. MLC #("\u{00A7}")8.4
presents the same move as course-of-values recursion (Theorem 8.4.1) and as
recursion on a finite set of predecessors (Theorem 8.4.2).

== Well-Founded Recursion

Calls such as `halves (n / 2)` or Euclid's remainder step are not immediate
subterms of the input, so structural recursion (@ch08-def-subterm) cannot accept
them. Justifying such definitions requires replacing the subterm relation with
any _well-founded_ relation---defined via minimal elements or inductive accessibility
below (and equivalent to the absence of infinite descending chains under Dependent
Choice).

#definition("Well-founded relation")[
  A binary relation $prec$ on a set or type $A$ is _well-founded_ if every nonempty
  subset $S subset.eq A$ has a $prec$-minimal element (there exists $m in S$ such that no
  $x in S$ satisfies $x prec m$). In type theory the primitive formulation is the
  inductive accessibility predicate: $a$ is _accessible_ if every $b prec a$ is
  accessible, and $prec$ is well-founded if every $a : A$ is accessible.
] <ch08-def-well-founded>

If $prec$ satisfies the minimal-element condition, it cannot admit an infinite
descending sequence $a_0 succ a_1 succ a_2 succ dots$: otherwise the nonempty set
$\{a_n : n in NN\}$ would have no $prec$-minimal element (this direction uses no
choice principle). Conversely, showing that the absence of infinite descending
sequences implies every nonempty subset $S subset.eq A$ has a minimal element
requires *Dependent Choice*: if $S$ had no minimal element, then every $x in S$
would have some $y in S$ with $y prec x$, and constructing a descending chain
$a_0 succ a_1 succ dots$ makes countably many dependent choices. For concrete
graded structures in these notes---such as $NN$ under $<$ or finite syntax trees
ordered by subterm height---induction on height avoids choice entirely.

The usual order on $NN$ is well-founded, and so is the lexicographic order on
$NN times NN$; the usual order on $ZZ$ is not, since $ZZ$ has no least element
and $0 > -1 > -2 > dots$. The subterm relation of @ch08-thm-subterm-wf is
well-founded, which is why structural recursion terminates.

#theorem("Well-founded induction")[
  Let $prec$ be a well-founded relation on $A$. If for every $a : A$ the assumption
  $forall b prec a, P(b)$ implies $P(a)$, then $P(a)$ for every $a$.
] <ch08-thm-wf-induction>

#proof[
  Suppose for contradiction that some $a$ fails $P$. Let $S = \{a | not P(a)\}$,
  which is nonempty, and choose a $prec$-minimal element $a in S$, which exists by
  well-foundedness. For every $b prec a$, minimality gives $P(b)$. The hypothesis
  applied to $a$ then gives $P(a)$, a contradiction.
]

The measure-based formulation is the workhorse of termination proofs. Given a
function $m : A -> NN$ and a recursive clause that calls itself only at arguments
of strictly smaller measure, the recursion is justified by well-founded induction
on the relation $b prec' a :<=> m(b) < m(a)$, which is well-founded because it is
the inverse image of a well-founded relation. MLC #("\u{00A7}")8.4 states the
number-theoretic version: if $g, h, m, k$ are primitive recursive and $f$
satisfies
$ f(x) = h(x, f(k(x))) "if" m(k(x)) < m(x), quad f(x) = g(x) "otherwise" $
Then $f$ is primitive recursive (Theorem 8.4.1). The theorem is stronger than
mere well-definedness: it says that the recursion can be simulated inside a weak
arithmetic, which is the subject of Part III. MLC #("\u{00A7}")8.5 goes further and identifies
when recursion along a general well-founded relation is still primitive
recursive, via lexicographic orders on tuples (Theorem 8.5.1).

#example("Euclid's algorithm")[
  Define $gcd (a, b)$ by $gcd (a, 0) = a$ and
  $gcd (a, b + 1) = gcd (b + 1, a mod (b + 1))$. The recursive call decreases the
  measure $m (a, b) = b$, because $a mod (b + 1) < b + 1$; hence the recursion is
  justified by well-founded induction on $NN$ and terminates on every input. Lean
  checks the obligation `a % (b + 1) < b + 1` and generates the induction
  principle `gcd.induct`, which is used to prove `gcd_pos`: if $a > 0$ or $b > 0$
  then the value is positive.
] <ch08-ex-euclid>

#lean-source("/lean/Foundations/InductionAndRecursion.lean", "ch08-wellfounded")
#lean-snippet("/lean/Foundations/InductionAndRecursion.lean", "ch08-wellfounded")

The `decreasing_by` block is the termination obligation. The equation lemma
`gcd.eq_2` is what replaces the definitional unfolding that a structurally
recursive definition would have; note that the defining equations of a
well-founded recursion are *not* definitional in general, so the user must
rewrite with the generated equations. This is the same phenomenon as with
`Nat.strongRecOn` above.

A recursive equation is not by itself a definition, and well-foundedness is what
makes the difference.

#example("An equation with no solution")[
  The specification $f(n) = f(n + 1) + 1$ has no solution $f : NN -> NN$:
  iterating gives $f(0) = f(k) + k$ for every $k$, so $f(0) >= k$ for every $k$,
  which is impossible. Adding a _decreasing_ measure is exactly what rules out
  this kind of circularity: with $m(n) = n$ the recursive call would have to be at
  an argument of smaller measure, which $n + 1$ is not.
] <ch08-ex-no-solution>

== Sets as Predicates

In Lean a set is not a new primitive: it is a predicate on a type.

#recall("Sets as predicates")[
  Matching the subset operations of @co2-def-set and @co2-def-subset, a _set_ on a
  type $alpha$ in Lean is a predicate $"Set" alpha := alpha -> "Prop"$, with
  membership $x in A :<=> A (x)$, set-builder notation
  $\{x : alpha | p (x)\} := "fun" x => p (x)$, and $union$, $inter$, $without$, and
  $subset.eq$ defined pointwise by $or$, $and$, $not$, and $->$.
] <ch08-def-set>

#recall("Extensionality for predicate sets")[
  By @co2-thm-extensionality, two sets $A, B : "Set" alpha$ are equal if and only if
  $x in A <=> x in B$ for every $x : alpha$. In Lean (`Set.ext`), this reduces
  $A(x) <=> B(x)$ to $A(x) = B(x)$ by propositional extensionality (`propext`) and
  then to $A = B$ by function extensionality (`funext`).
]

#recall("Set algebra as predicate algebra")[
  Distributive and complement laws such as
  $(A union B) inter C = (A inter C) union (B inter C)$, $A union A^c = "univ"$, and
  $A inter A^c = emptyset$ hold by @co2-thm-distributive and @co2-thm-de-morgan;
  in Lean, `ext x; simp` or `ext x; by_cases` reduces them to propositional
  tautologies, and the module checks `(Set.univ : Set Nat) ^ {} = {}`.
]

#remark("This is not set theory")[
  The typed membership relation has no global counterpart: $x in A$ is well-typed
  only when $x : alpha$ and $A : "Set" alpha$, so $A in A$ is a type error and
  Russell's paradox cannot even be stated. The formula
  $\{x : alpha | x in.not x\}$ is ill-typed for the same reason: the variable $x$
  ranges over $alpha$, so the second occurrence of $x$ is not a set of elements
  of $alpha$. Sets are stratified: $"Set" alpha$ lives in a universe above
  $alpha$, so there is no set of all sets, only a set of all subsets of a given
  type. Separation is automatic (any predicate cuts out a set), but comprehension
  is type-bounded, and there is no need for a foundation axiom to exclude
  circular membership. The trade-off is that every mathematical object has a
  type, and comparing objects of different types requires an explicit coercion or
  an isomorphism, whereas set theory has a single universe with a global
  membership relation.
]

== Relations, Closures, and Equivalence Relations

#recall("Relations and equivalence in type theory")[
  In the sense of @co3-def-relation and @co3-def-equivalence, a _relation_ on a type
  $alpha$ is a predicate $r : alpha -> alpha -> "Prop"$, and an _equivalence relation_
  is reflexive, symmetric, and transitive. A function $f : alpha -> beta$ _respects_
  $r$ if $r(a, b)$ implies $f(a) = f(b)$ for all $a, b$.
]

The reflexive-transitive closure of a relation is defined inductively, by the
rules of @ch08-def-inductive-type; it is the smallest relation that contains $r$
and is reflexive and transitive.

#definition("Reflexive-transitive closure")[
  Let $r$ be a relation on $alpha$. The relation $r^*$ is generated by the rules
  $r^*(a, a)$ for every $a$, and: from $r^*(a, b)$ and $r(b, c)$ infer
  $r^*(a, c)$. This is the `Star` of the Lean module, with constructors
  `Star.refl` and `Star.tail`; similarly one defines the symmetric closure and the
  equivalence closure generated by $r$.
] <ch08-def-star>

#proposition("The closure is the least reflexive transitive relation")[
  $r^*$ is reflexive and transitive, contains $r$, and is contained in every
  reflexive transitive relation that contains $r$.
] <ch08-prop-star-least>

#proof[
  Reflexivity is the first rule and containment of $r$ is the second rule applied
  to reflexivity. For transitivity, let $r^*(a, b)$ and $r^*(b, c)$; we prove
  $r^*(a, c)$ by induction on the derivation of $r^*(b, c)$. In the reflexive
  case $b = c$ and the claim is the first hypothesis; in the step case
  $r^*(b, d)$ and $r(d, c)$, the induction hypothesis gives $r^*(a, d)$ and the
  second rule gives $r^*(a, c)$.

  For leastness, let $s$ be reflexive, transitive, and contain $r$. We show
  $r^*(a, b)$ implies $s(a, b)$ by induction on the derivation: the reflexive
  case is reflexivity of $s$, and the step case follows from transitivity of $s$
  and containment of $r$.
]

In the predicate-as-set reading of @ch08-def-set, the equivalence classes
$[a] = \{b : alpha | b approx a\}$ (@co3-def-class) partition $alpha$ with
$[a] = [b]$ if and only if $a approx b$ (@co3-thm-classes-partition), forming
the quotient set $alpha \/ approx = \{[a] | a in alpha\}$ (@co3-def-quotient).

== Quotient Types

A quotient type is the type-theoretic counterpart of the quotient set, with the
classes replaced by a new type and the identification made primitive.

#definition("Setoid and quotient type")[
  A _setoid_ on a type $alpha$ is a pair consisting of a relation $approx$ and a
  proof that it is an equivalence relation. The _quotient type_
  $alpha \/ approx$ has a constructor $[-] : alpha -> alpha \/ approx$, the class
  map, subject to the identification rule: $[a] = [b]$ if and only if
  $a approx b$. Every element of the quotient is a class.
] <ch08-def-quotient>

#recall("The quotient lift principle")[
  As the type-theoretic counterpart of @co3-thm-quotient-universal, if $approx$ is a
  setoid on $alpha$ and $f : alpha -> beta$ respects $approx$, there is a unique
  function $overline(f) : alpha / approx -> beta$ satisfying $overline(f) ([a]) = f(a)$
  for all $a$. Existence is the quotient recursor applied to the respect proof (with
  the equation as its computation rule), and uniqueness holds because every element
  of the quotient is a class.
] <ch08-thm-quot-lift>

The hypothesis "$f$ respects $approx$" is usually called a _well-definedness
obligation_: it is a mathematical statement that must be proved before the
function on classes exists. In set theory the same obligation appears as the
proof that the value of the operation does not depend on the chosen
representative; in type theory it is a proof term, and the quotient recursor will
not typecheck without it.

#recall("The integers via quotient types")[
  Using the difference-pair equivalence $(a, b) approx (c, d) :<=> a + d = c + b$ and
  well-defined addition $[(a, b)] + [(c, d)] = [(a + c, b + d)]$ of @co3-ex-integers,
  negation swaps the entries and the map $[(a, b)] |-> (a : ZZ) - b$ is well defined.
  The Lean module implements negation and this homomorphism with `Quot.lift` and
  proves `neg_neg` and `toInt_neg` by quotient induction.
]

#lean-source("/lean/Foundations/InductionAndRecursion.lean", "ch08-quotient")
#lean-snippet("/lean/Foundations/InductionAndRecursion.lean", "ch08-quotient")

#recall("The integers modulo two")[
  Specializing @co3-ex-residues to $n = 2$ gives the quotient type $ZZ / approx$ with
  two elements, the classes of $0$ and $1$, and lifted addition. This is the smallest
  example in which the quotient is not a subtype of the original type and the class
  map is not injective.
]

#remark("Quotient types versus quotient sets")[
  In set theory the quotient set is a set of sets: its elements are the
  equivalence classes $[a]$, and every statement about the quotient is a
  statement about those sets, with the representative-dependence checked by hand.
  In type theory the quotient is a primitive new type, with no underlying set of
  classes and no canonical choice of representative; the class map $[-]$ is not
  injective, and the only way to define a function out of the quotient is through
  the lift principle, which forces the well-definedness proof into the open. The
  universal property is the same in both accounts: the quotient is the coequalizer
  of the two projections from the relation to $alpha$, so a function out of it is
  the same thing as a function on $alpha$ that identifies related points. What
  type theory gives up is the ability to inspect representatives after the fact;
  what it gains is that the identification is an axiom with a computation rule
  rather than a set-theoretic construction whose details must be re-verified for
  every operation.
]

== Structures and Type Classes

#recall("Structures as dependent records")[
  As introduced in #part-ref(<ch09-def-structure-class>, [Part III's definition of Lean structures]),
  a _structure_ is a dependent record type: a finite list of fields, each with a type
  that may depend on the preceding fields, bundling values for all fields. For example,
  an `OpStructure alpha` has a field `op : alpha -> alpha -> alpha`, and a `Semigroup alpha` extends it with
  `assoc : forall  a b c, op (op a b) c = op a (op b c)`.
]

#definition("Extension and inheritance")[
  If $S$ is a structure, a structure $T$ that _extends_ $S$ has all the fields of
  $S$ plus new ones; the projection $T -> S$ forgets the new fields, and the
  fields of $S$ are accessible on a term of $T$ by projection. In Lean this is the
  `extends` clause, which generates the parent field and the coercion.
] <ch08-def-structure-extension>

#recall("Groups as structures over a carrier parameter")[
  A group structure on a type $alpha$ packages the operations ($op$, $e$, $"inv"$) and
  laws of @co6-def-group with $alpha$ as a _parameter_ rather than a field. Unlike the
  set-theoretic tuple $(G, op, e, "inv")$ where $G$ is a component, the two
  presentations are intertranslatable while keeping the carrier visible to the type
  checker.
]

#recall("Type classes and instance search")[
  By #part-ref(<ch09-def-structure-class>, [Part III's definition of type classes]), a
  _type class_ registers instances for elaborator synthesis (for example, discharging
  goals of the form `AssocOp alpha`). Instance search is a bounded proof search over the
  declared instances with backtracking and priorities; it is not guaranteed to
  terminate, so the instance graph must remain acyclic.
]

#recall("Associativity across structures and classes")[
  For an associative operation $ast$ (@co6-def-associative), fourfold reassociation
  $((a ast b) ast c) ast d = a ast (b ast (c ast d))$ holds by two applications of
  associativity whether packaged as a structure or as a type class; only the argument
  mechanism differs. In the module, `Semigroup.assoc4` takes the structure explicitly,
  whereas `assoc4_class` leaves the carrier implicit and obtains associativity by
  instance search (applying to `Nat` via `Nat.add_assoc`).
]

#remark("Why algebraic hierarchies are built this way")[
  Bundling the carrier into the structure gives a single object to quantify over
  and definitional projections; leaving it as a parameter, as in a class, lets
  several structures coexist on one type and lets notation be resolved by
  inference. The cost of classes is that the instance graph must be coherent: two
  paths to the same structure must produce definitionally equal instances, or the
  same theorem can be proved about what look like the same objects but are
  different terms. The cost of bundling is that transporting a structure along an
  isomorphism requires work, and that the carrier cannot be inferred from the
  operations. Real libraries mix the two: the carrier is a parameter, the
  operations and laws are fields, and inheritance is factored through `extends` so
  that a group is a monoid is a semigroup.
]

== Abstraction and Universal Properties

The recursor of @ch08-thm-recursor-initial is often the _definition_ of the type
rather than a theorem about it. Stated for `Nat`, initiality says: for every type
$X$, every $x_0 : X$, and every $s : X -> X$, there is exactly one $f : NN -> X$
with $f(0) = x_0$ and $f(n + 1) = s (f(n))$. That is the ordinary recursion
theorem of Part III, and it is also the specification of `Nat.rec`.

#proposition("Initiality determines the type up to isomorphism")[
  Let $I$ and $I'$ be two inductive types with the same constructor signature.
  Then there are homomorphisms $f : I -> I'$ and $g : I' -> I$ with
  $g compose f = "id"$ and $f compose g = "id"$.
] <ch08-prop-initial-iso>

#proof[
  Initiality of $I$ gives a homomorphism $f : I -> I'$, and initiality of $I'$
  gives $g : I' -> I$. The composite $g compose f : I -> I$ is a homomorphism, and
  so is the identity; uniqueness in the initiality of $I$ gives $g compose f = "id"$.
  Symmetrically $f compose g = "id"$.
]

This is the sense in which an inductive type is characterized by its eliminator:
the only facts used in @ch08-prop-initial-iso are existence and uniqueness of
homomorphisms, that is, the recursor and the induction principle. A theorem
proved from the recursor alone therefore holds of every presentation of the
signature, which is exactly the abstraction step that the structure/class
distinction of the previous section packages syntactically.

== Four Accounts of Induction <ch08-sec-comparison>

First-order Peano arithmetic, full second-order arithmetic, dependent type
theory, and ZF set theory each formalize induction on $NN$ (and analogously on
any inductive type), yet they separate sharply on whether they pin down $NN$ up
to isomorphism and whether their consequences can be effectively enumerated.

#recall("First-order Peano arithmetic")[
  By #part-ref(<ch06-def-pa>, [Part III's definition of Peano arithmetic]), PA in the
  language with $0$, $S$, $+$, and $times$ consists of the defining arithmetic equations
  together with a countable induction _schema_---one axiom per first-order formula
  $phi (x, y_1, dots, y_k)$ rather than a single statement quantifying over subsets.
]

#recall("Nonstandard models of PA")[
  By #part-ref(<ch06-ex-nonstandard>, [Part III's nonstandard model construction]), if
  PA is consistent it has a model not isomorphic to $NN$: adjoining a new constant $c$
  and the sentences $c > 0, c > 1, dots$ leaves every finite subset satisfied by $NN$
  for large enough $c$, so compactness (@ch04-thm-compactness) yields a model in which
  $c$ exceeds every numeral.
]

The expressive limitation is exactly the schema: PA can state induction for each
formula of its language, but it cannot quantify over arbitrary subsets of $NN$.
Second-order arithmetic removes the restriction by quantifying over properties
directly.

#definition("Second-order induction")[
  Second-order arithmetic has the same language as PA, together with set variables
  $X, Y, dots$ and the binary predicate $in$. Its induction axiom is the single
  statement
  $ forall X, (X (0) and forall n, (X (n) -> X (S n))) -> forall n, X (n) $
  with $X$ ranging over all subsets of the domain in the standard (full)
  semantics.
] <ch08-def-second-order-induction>

#theorem("Second-order induction is categorical")[
  Under the full semantics, any two models of the second-order Peano axioms are
  isomorphic.
] <ch08-thm-second-order-categorical>

#proof-sketch[
  Let $M$ and $N$ be models. Define $f : M -> N$ by recursion:
  $f (0_M) = 0_N$ and $f (S_M (x)) = S_N (f (x))$; this is legitimate because the
  recursion is on the initial segment generated by $0_M$ and $S_M$. The induction
  axiom, applied in $M$ to the set of elements at which $f$ is defined, shows that
  $f$ is total, and applied in $N$ to the image shows that $f$ is surjective;
  injectivity follows by induction on the equation $S_M (x) = S_M (y)$. Hence $f$
  is an isomorphism.
]

#reference-note[
  With full second-order semantics, the set of valid sentences is not recursively
  enumerable, so no effective proof system is complete for it; compactness and the
  L#("\u{00F6}")wenheim--Skolem theorems fail, and truth for the standard model is not
  arithmetically definable. These are standard limitative results, proved outside
  these notes; MLC #("\u{00A7}")15 develops the semantics of second-order logic and
  arithmetic, and the corresponding incompleteness phenomena are the subject of
  Part III.
]

The two remaining accounts avoid the schema in different ways. Dependent type
theory makes induction a _rule_, and set theory makes it a _theorem about a
particular set_.

#definition("The type-theoretic recursor as an induction principle")[
  In a dependent type theory with a type `Nat`, the eliminator is the constant
  $ "Nat.rec" : \{M : NN -> "Sort" u\} -> M 0 -> (Pi n, M n -> M (n + 1)) -> Pi n, M n $
  with the definitional computation rules of the previous sections. Its
  propositional instance is induction; its type-valued instances are recursion;
  and its dependent instances are simultaneous recursion and induction.
] <ch08-def-lean-recursor>

#definition("The set-theoretic natural numbers")[
  In set theory, a set $x$ is _inductive_ if $emptyset in x$ and $y in x$ implies
  $y union \{y\} in x$. The axiom of infinity asserts that an inductive set
  exists, and the natural numbers are defined as
  $
    omega = inter.big \{x | x "is inductive"\}
  $
  with $0 = emptyset$ and $S (n) = n union \{n\}$. Induction on $omega$ is the
  theorem that any subset of $omega$ containing $emptyset$ and closed under $S$
  is all of $omega$.
] <ch08-def-omega>

Each account can express something the others cannot. The first-order schema can
be stated in a recursively axiomatizable theory with an effective complete proof
system for first-order semantic consequence (while remaining subject to the
incompleteness theorems of Part III for truth in $NN$). It cannot quantify over
all properties, which is what produces nonstandard models and the failure of
categoricity. Second-order induction with full semantics is finitely axiomatized
and categorical, pinning down $NN$ up to isomorphism, but it has no effective
complete proof system: categoricity and effective completeness are incompatible
(any effectively axiomatized system --- including ZF and dependent type theory ---
remains incomplete for truth in the standard natural numbers by G#("\u{00F6}")del's
incompleteness theorem). The type-theoretic recursor quantifies over all type families of
the ambient theory, so it has the strength of a second-order principle without a
schema, and its computation rules are definitional, which is why proofs in a
proof assistant compute; the price is a much stronger ambient theory, whose
consistency is not provable in PA, and G#("\u{00F6}")del's theorems still apply to the theory
as a whole. The set-theoretic definition derives induction from the leastness of
$omega$, with quantification over all subsets provided by the ambient power set;
it is a theorem of ZF rather than a primitive rule, its consistency strength is
far above PA, and its justification depends on the set-theoretic axioms
(infinity, separation, and regularity for the membership induction that underlies
the construction). All four frameworks are effectively axiomatized (PA and ZF by
recursive schemas, second-order arithmetic finitely, and type theory by effective
rules), and both first-order PA and first-order ZF admit effective complete proof
systems for first-order semantic consequence; effective axiomatizability is not
effective completeness for truth in $NN$, which remains incompatible with
categoricity by G#("\u{00F6}")del's incompleteness theorem.

#data-table(
  (
    ([PA], [one axiom per formula], [no], [yes]),
    ([Second order], [one axiom, all subsets], [yes], [yes]),
    ([Type theory], [one rule, all type families], [yes, up to isomorphism], [yes]),
    ([Set theory], [theorem about $omega$], [yes], [yes]),
  ),
  columns: (0.95fr, 2.0fr, 1.45fr, 1.5fr),
  header: ([Account], [Induction statement], [Categorical?], [Effectively \ axiomatized?]),
)
The comparison also explains a design choice of these notes. We stated the
metatheorems of Part III for first-order logic, where the induction schema
is a syntactic object and compactness applies; we state the results about
inductive types as rules of the ambient type theory, where the eliminator is
primitive and the computation rules are definitional. Neither account is a weaker
version of the other: they formalize different things, and the choice between them
is the choice between a finitary axiomatization with nonstandard models and a
strong ambient theory with definitional computation.

== Exercises

#exercise("Closure and leastness")[
  Let $G$ be a group and $S subset.eq G$ a subset. Write down a set of rules on
  the carrier of $G$ whose generated set is the subgroup generated by $S$, and use
  @ch08-prop-least-fixed to show that it is a subgroup contained in every subgroup
  containing $S$.
] <ch08-exer-closure>

#exercise("Formation sequences")[
  Prove @ch08-prop-derivable in full, including the induction on the position in a
  formation sequence. Then show that an element is derivable if and only if it has
  a formation sequence whose last entry is that element.
] <ch08-exer-formation>

#exercise("Structural induction on lists")[
  Define `rev : List alpha -> List alpha` and `append : List alpha -> List alpha -> List alpha` by
  structural recursion. Prove
  `append_assoc : append (append xs ys) zs = append xs (append ys zs)` by
  structural induction, and then prove `rev (rev xs) = xs` by structural
  induction, stating clearly where the associativity lemma is used.
] <ch08-exer-rev>

#exercise("The recursor for a user-defined type")[
  For `Tree alpha` as in the module, state the type of `Tree.rec`, define
  `depth : Tree alpha -> Nat` with it, and prove that the result agrees with the
  pattern-matching definition. Then state the induction principle generated for
  `Tree` and explain why it has one hypothesis per recursive argument of the
  constructors.
] <ch08-exer-recursor>

#exercise("From ordinary to complete induction")[
  Give the derivation of complete induction from ordinary induction in full
  detail, including the definition of the auxiliary statement $Q(n)$ and the two
  uses of the hypothesis $H$. Then derive ordinary induction from complete
  induction, and explain why the two principles are equivalent.
] <ch08-exer-strong>

#exercise("Well-founded recursion and non-termination")[
  (a) Define binary exponentiation $a^n$ by recursion on $n$ that halves the
  exponent, with measure $m(n) = n$, and prove that the measure decreases.
  (b) Show that the specification $f(n) = f(n + 1) + 1$ has no solution
  $f : NN -> NN$, and explain which well-foundedness condition fails.
  (c) Show that the usual order on $ZZ$ is not well-founded.
] <ch08-exer-wf>

#exercise("A quotient by parity")[
  Let $approx$ be the relation on $ZZ$ given by $a approx b$ if and only if
  $2 divides a - b$. Show that $approx$ is an equivalence relation, define
  addition on the quotient $ZZ \/ approx$ by the lift principle, prove the
  well-definedness obligation, and prove that the quotient has exactly two
  elements.
] <ch08-exer-quotient>

#exercise("Structures and classes")[
  Define a structure for a monoid and a type class for the same data. State and
  prove the theorem $a^(m + n) = a^m ast a^n$ in both presentations, and explain
  which presentation makes the theorem easier to reuse and which makes the
  hypothesis explicit. Relate your answer to the coherence problem for instance
  search.
] <ch08-exer-structures>

#import "/notes/common/template.typ": corollary, definition, example, exercise, key-idea, lean-source, lemma, prerequisites, proof, proof-sketch, proposition, recall, reference-note, remark, solution, theorem
#import "/notes/parts/01-foundations/lib.typ": reading-guide
#import "/notes/common/lean.typ": lean-snippet
#import "/notes/common/references.typ": part-ref

= Formal Syntax and Model Semantics <co7>

Chapter 1 wrote down grammars for first-order terms and formulas and evaluated propositional formulas by truth tables, while Chapter 6 studied concrete algebraic structures such as groups and monoids. Yet treating formal syntax itself as a mathematical object raises two immediate obstructions that natural-number induction (@co5) does not settle on its own. First, why can a finite string of symbols be parsed in only one way---what stops one term from being a proper prefix of another, so that recursive operations like length and evaluation remain well defined? Second, once quantifiers bind variables, formulas such as $forall x, R(x)$ and $forall y, R(y)$ must denote the same assertion, collapsing distinct syntactic pairs onto one equivalence class while naive textual substitution inside $exists y, (x < y)$ captures free variables.

A parallel gap separates a bare list of vocabulary symbols from its mathematical interpretations: the same group axioms hold in symmetries of a square and in integer residue classes, yet we need a general notion of an interpretation over an arbitrary domain---together with variable assignments for free variables---that turns syntactic substitution into assignment updates and proves that isomorphic interpretations satisfy the exact same sentences.

#prerequisites[
  - *Formal Core:* Propositional connectives, truth assignments, first-order signatures, terms, formulas, equality, and free versus bound variables from @co1 (@co1-def-formula, @co1-def-truth-assignment, @ch01-def-language, @ch01-def-terms, @ch01-def-equality, @ch01-def-formulas, @ch01-def-free-vars); equivalence relations and quotients from @co3 (@co3-def-equivalence, @co3-def-quotient, @co3-thm-quotient-universal); functions, composition, and bijections from @co4 (@co4-def-function, @co4-def-composition, @co4-def-bijective); inductively generated sets, rule induction, and natural-number recursion from @co5 (@co5-def-inductive-set, @co5-thm-least-closed, @co5-thm-generated-induction, @co5-thm-recursion); algebraic operations and homomorphisms from @co6 (@co6-def-operation, @co6-def-homomorphism, @co6-def-isomorphism).
  - *Informal intuition (for motivation only):* Arithmetic on $NN$ and $ZZ$, directed graphs, and groups motivate the signature and structure examples; all theorems and proofs depend strictly on #ref(<co1>)--@co6.
]

#reading-guide((
  ([Signatures, terms, and free generation], [#("\u{00A7}")1.1--1.3; #("\u{00A7}")2.1], [#("\u{00A7}")4.1], [#("\u{00A7}")7.1--7.2]),
  ([Unique readability, binding, and substitution], [#("\u{00A7}")1.3--1.6], [#("\u{00A7}")4.1--4.2], [#("\u{00A7}")7.1--7.2]),
  ([Propositional semantics], [#("\u{00A7}")3.1--3.5], [#("\u{00A7}")4.2], [#("\u{00A7}")2.1--2.3; #("\u{00A7}")3.3]),
  ([Structures, Tarski satisfaction, and theories], [#("\u{00A7}")5.1--5.6], [#("\u{00A7}")10.1], [#("\u{00A7}")4.1]),
  ([Homomorphisms, embeddings, and isomorphisms], [#("\u{00A7}")5.5--5.6], [---], [---]),
))

== Languages and Signatures

#recall("Signatures, terms, and formulas")[
  From @co1-sec-language, a signature $L = (F, R, a)$ consists of disjoint sets of function and relation symbols with arities $a : F union R -> NN$ (@ch01-def-language); terms are built from variables and constants by applying function symbols (@ch01-def-terms); and formulas are built from $bot$, $s = t$, and $R_0(t_0, dots, t_(k-1))$ by connectives and quantifiers, with free variables $"fv"(A)$ (@ch01-def-formulas, @ch01-def-free-vars).
]

Every expression studied below is one of those syntactic objects from @co1-sec-language; this chapter proves their parsing, substitution, and semantic properties mathematically.

Disjointness of $F$ and $R$ prevents a string from parsing as both a term and an atomic
formula. Because the arity map $a$ is part of the signature, a single symbol cannot be
overloaded with two arities (e.g., $1$ and $2$); later in this chapter,
@ch01-thm-unique-readability relies on this when deducing matching arities from matching
leading symbols.

#remark("Terminology")[
  MLC uses "language" where other texts write "signature" or "vocabulary"; all three name
  the triple $L = (F, R, a)$, and a structure interpreting it is an _$L$-structure_.
  Calling $L$ a _first-order_ language reflects the quantifier restriction introduced
  below rather than any feature of the signature: variables range only over elements of
  the universe, not over relations or functions.
]

== Terms: Grammar and Closure

Chapter 1 gives the terms of $L$ in two descriptions (@ch01-def-terms): an inductive
grammar, and the smallest set of strings containing the variables and constants and closed
under the function symbols. The two agree, and the rest of the chapter relies on
their agreement: induction on the grammar yields the closure conditions, with the
$n = 0$ production giving the constant clause, while minimality ensures grammar
decomposition and therefore structural induction.

Minimality cannot be dropped. The set of all strings over the alphabet
is already closed under the function-symbol operation, so a description by closure alone
would accept malformed strings such as $f($ and $"mul"(e, )$. Relation symbols are absent
from term formation because terms denote elements of a universe rather than truth-valued
assertions. In the closure clause $t_0, dots, t_(k-1)$ are metavariables ranging over
elements of the set under construction, not object-language variables, so the intersection
definition is non-circular.

What these two descriptions do not yet give is a parser: a string might in principle be
built in two ways, or one term might be a prefix of another. @co7-sec-readability settles
that question, and with it the recursion principle of @ch01-thm-recursion.

== Inductive Generation and Structural Recursion

#recall("Rule-generated sets and induction")[
  By @co5-def-inductive-set, @co5-thm-least-closed, and @co5-thm-generated-induction, the set generated by a collection of rules is the least closed set, and every property preserved by the rules holds on the whole generated set.
]

Defining size, substitution, and semantic evaluation on terms requires recursion over
arbitrary multi-arity constructors rather than natural numbers alone. Rule induction from
@co5 already proves universal properties of generated sets, but it does not by itself
justify defining a function by cases on the last rule: an element may have several
derivations, causing recursive clauses to assign conflicting values. Freeness is the
extra hypothesis that rules out such overlap.

#definition("Freely generated set")[
  Let $A$ be a set generated by a collection $F$ of constructor functions $A^k -> A$ of various arities, constants being the case $k = 0$; regard each constructor as the rule taking its $k$ arguments as premises and returning its value. Then $A$ is _freely generated_ by $F$ if (i) every $f in F$ is injective on $A$, and (ii) the images of distinct functions in $F$ are disjoint:
  $
    &"(i)" quad forall f in F "of arity" k, forall vec(a), vec(b) in A^k, \
    &quad quad quad (f (vec(a)) = f (vec(b)) ==> vec(a) = vec(b)), \
    &"(ii)" quad forall f, g in F, quad (f != g ==> "im"(f) inter "im"(g) = emptyset).
  $
] <ch01-def-free>

#example("Free versus non-free generation")[
  The natural numbers $NN$ are freely generated by $0$ and successor $S$: $S$ is injective and $0$ lies outside the image of $S$. By contrast, the residue classes $ZZ slash 2 ZZ$ are generated by $[0]$ and $S([k]) = [k+1]$, yet they are not freely generated because $S(S([0])) = [0]$ violates disjointness of images: trying to define $f([0]) = 0$ and $f(S(x)) = 1 + f(x)$ fails immediately since $[0] = S(S([0]))$ would force $0 = 2$.
] <co7-ex-free-vs-nonfree>

Condition (ii) applies across different arities: if $f$ is $k$-ary, $g$ is $m$-ary, and
$f (a_0, dots, a_(k-1)) = g (b_0, dots, b_(m-1))$, then $f = g$ and hence $k = m$.
Together, (i) and (ii) ensure that every element of $A$ arises from a unique constructor
and a unique tuple of arguments. For terms of a signature, the constructors are the
$0$-ary maps selecting each variable and constant symbol together with
$(t_0, dots, t_(k-1)) |-> f (t_0, dots, t_(k-1))$ for each $f in F$;
@ch01-thm-unique-readability proves that these satisfy (i) and (ii).

Extending #part-ref(<co5-thm-recursion>, [Part I Chapter 5's recursion theorem for natural
numbers]) to arbitrary constructor systems requires free generation for existence, while
minimality alone yields uniqueness.

#theorem("Recursion on a freely generated set")[
  Suppose $A$ is freely generated by $F$, the elements of $F$ being
  functions of various arities, constants being the case $k = 0$. Let $B$ be a set, and
  suppose that with each $k$-ary $f in F$ is associated a $k$-ary function
  $g_f : B^k -> B$. Then there is a unique function $phi : A -> B$ such that
  $ phi (f (a_0, dots, a_(k-1))) = g_f (phi (a_0), dots, phi (a_(k-1))) $
  for every $f in F$ and all $a_0, dots, a_(k-1) in A$.
] <ch01-thm-recursion>

*Proof strategy.* Rather than constructing finite approximations step by step as on $NN$, build the graph $R subset.eq A times B$ of $phi$ directly as the smallest relation closed under the target equations. Minimality proves that every $a in A$ has at least one partner in $R$, while injectivity and disjoint images ensure that deleting any spurious second partner $(a, b)$ still leaves a closed relation, forcing $R$ to be single valued.

#proof[
  The idea is to construct the graph of $phi$ as the smallest relation $R subset.eq A times B$ closed under the recursive clauses, and then use minimality and free generation to verify that $R$ is single valued and total.

  Call a relation $S subset.eq A times B$ _closed_ if it satisfies the two clauses

  + $(c, g_c) in S$ for every constant $c in F$;
  + whenever $f in F$ is $k$-ary with $k >= 1$ and $(a_i, b_i) in S$ for all $i < k$,
    then
$
      (f (a_0, dots, a_(k-1)), g_f (b_0, dots, b_(k-1))) in S.
$

  There is at least one closed relation, namely $A times B$, so the intersection $R$ of
  all closed relations is well defined. _Claim 1: $R$ is closed._ Each clause is
  preserved by intersection: if every closed $S$ contains $(c, g_c)$, then so does $R$;
  and if every closed $S$ contains $(a_i, b_i)$ for all $i$, then every such $S$
  contains $(f (vec(a)), g_f (vec(b)))$, so $R$ does too.

  _Claim 2: for every $a in A$ there is exactly one $b in B$ with $(a, b) in R$._ By the
  minimality of the generation of $A$, it suffices to show that the set
  $
    C = {a in A : "there is exactly one" b "with" (a, b) in R}
  $
  contains the generators
  and is closed under every $f in F$.

  For a generator, i.e. a constant $c in F$: $(c, g_c) in R$ by Claim 1, so existence
  holds. For uniqueness, suppose $(c, b) in R$ with $b != g_c$ and put
  $S = R without {(c, b)}$. We show that $S$ is closed. Constants: for $d != c$ the pair
  $(d, g_d)$ survives because first components differ, and for $d = c$ the pair
  $(c, g_c)$ survives because $b != g_c$. Positive arity: a pair generated by the second
  clause has first component $f (vec(a))$, which cannot equal $c$, since by free
  generation the image of a positive-arity operation is disjoint from the set of
  generators. So no required pair is lost and $S$ is closed. But then $R subset.eq S$,
  because $R$ is the intersection of all closed relations, which contradicts
  $(c, b) in R without S$. Hence $b = g_c$.

  For the closure step, suppose $a_0, dots, a_(k-1) in C$ with unique partners
  $b_0, dots, b_(k-1)$, and put $a = f (a_0, dots, a_(k-1))$. Existence: $(a, g_f (vec(b)))$
  lies in $R$ by Claim 1. Uniqueness: suppose $(a, b) in R$ with $b != g_f (vec(b))$ and
  put $S = R without {(a, b)}$. Constants survive, since their first components are
  generators and $a = f (vec(a))$ is not one. A pair generated by the second clause from
  $h in F$ and a tuple $vec(c)$ has first component $h (vec(c))$; by free generation this
  equals $f (vec(a))$ only if $h = f$ and $vec(c) = vec(a)$, so the only required pair
  that could be affected is the one generated from $vec(a)$, whose second component is
  $g_f (vec(b)) != b$ and which therefore survives. So $S$ is closed, and again
  $R subset.eq S$ contradicts $(a, b) in R without S$. Hence $b = g_f (vec(b))$, and
  $a in C$.

  By Claim 2, $R$ is the graph of a total function $phi : A -> B$. It satisfies the
  recursion equation because $R$ is closed and $phi$ is single valued: the pair
  $(f (vec(a)), g_f (phi (vec(a))))$ lies in $R$, and $phi (f (vec(a)))$ is the unique
  second component of a pair in $R$ with first component $f (vec(a))$.

  _Uniqueness._ If $psi : A -> B$ satisfies the same equations, the set
  ${a in A : phi (a) = psi (a)}$ contains every constant --- both functions take the value
  $g_c$ there --- and is closed under each $f in F$, since the two values at
  $f (vec(a))$ are both $g_f$ applied to the values at the $a_i$. By minimality it is all
  of $A$, so $phi = psi$.
]

Each hypothesis enters at a distinct step: injectivity of $f$ ensures that no other
tuple $vec(c)$ yields $f (vec(a))$ in the closure step; disjointness of images prevents
deleting $(a, b)$ from removing a pair generated by another constructor (including
constants); and minimality turns closure of $C$ into totality of $phi$ and gives
uniqueness. Applied to terms via @ch01-thm-unique-readability, @ch01-thm-recursion
justifies the following operations.

#definition("Size, depth, and substitution")[
  For terms of a language $L$:
  + $"size"(t)$ is the number of nodes in the parse tree of $t$: it is $1$ for a
    variable or constant, and $1 + sum_(i<k) "size"(t_i)$ for
    $f (t_0, dots, t_(k-1))$.
  + $"depth"(t)$ is the length of the longest branch: it is $0$ for a variable or
    constant, and $1 + "max"_i "depth"(t_i)$ for $f (t_0, dots, t_(k-1))$.
  + $t[s\/x]$ is the result of replacing every occurrence of the variable $x$ in $t$ by
    the term $s$, with the evident recursive clauses. Since terms contain no binders,
    no renaming is needed in this case; the general definition for formulas does need
    it.
] <ch01-def-term-operations>

#example("Computing size, depth, and term substitution")[
  In the language of arithmetic, let $t = s(x) + 0$. Its two immediate subterms $s(x)$ and $0$ have sizes $2$ and $1$ and depths $1$ and $0$, so $"size"(t) = 1 + 2 + 1 = 4$ and $"depth"(t) = 1 + max(1, 0) = 2$. Substituting $y dot 0$ for $x$ replaces the single leaf $x$, giving $t[(y dot 0)\/x] = s(y dot 0) + 0$.
] <co7-ex-term-ops>

#proposition("Size dominates depth")[
  For every term $t$ of an arbitrary signature, $"depth"(t) + 1 <= "size"(t)$.
] <ch01-prop-size-depth>

#proof[
  Induct on $t$. For a variable or constant both sides are $1$. For
  $t = f (t_0, dots, t_(k-1))$ we have
  $
    "size"(t)
    &= 1 + sum_i "size"(t_i) \
    &>= 1 + sum_i ("depth"(t_i) + 1) \
    &>= 1 + "max"_i "depth"(t_i) + 1 \
    &= "depth"(t) + 1,
  $
  where the first inequality is the induction hypothesis and the second uses
  $k >= 1$ and
  $
    "max"_i "depth"(t_i) + 1 <= sum_i ("depth"(t_i) + 1).
  $
]

Equality holds if and only if every function symbol in $t$ has arity at most $1$
(@ch01-exer-size-depth); any symbol of arity at least $2$ adds at least one node off a
longest branch.

The Lean module below encodes terms for one fixed signature together with `size`,
`depth`, and `subst` (compare #part-ref(<co5-sec-lean>, [Part I Chapter 5's Lean section
on inductive types and recursors])). Object-language expressions are elements of an
inductive data type rather than Lean propositions in `Prop`, separating syntactic terms
from metatheoretic assertions about them.

#lean-source("/lean/Foundations/FormalLanguages.lean", "ch01-terms")
#lean-snippet("/lean/Foundations/FormalLanguages.lean", "ch01-terms")

Lean's equation compiler accepts `size`, `depth`, and `subst` because every recursive
call acts on a structurally smaller subterm, specializing @ch01-thm-recursion to the
inductive constructors; `induction` applies the corresponding minimality principle in
the substitution proofs below.

#lean-source("/lean/Foundations/FormalLanguages.lean", "ch01-induction")
#lean-snippet("/lean/Foundations/FormalLanguages.lean", "ch01-induction")

These two regions verify termination and the substitution equations only for one fixed
signature of terms, not the general metatheorem @ch01-thm-recursion over arbitrary
languages, and they exclude formulas with binders.

#lemma("Basic substitution lemmas")[
  For all terms $t, s$ and variables $x, y$:
  + $x[x\/x] = x$, and $y[x\/x] = y$ for $y != x$;
  + $t[x\/x] = t$;
  + If $y != x$, every variable occurring in $t[y\/x]$ is either $y$ or a variable
    occurring in $t$.
] <ch01-lem-subst-basic>

#proof[
  The first two clauses are immediate from the recursive definition. For the third,
  induction on $t$ shows that every variable of $t[y\/x]$ either is $y$ or already
  occurs in $t$: the variable case replaces $x$ by $y$ and leaves every other
  variable unchanged, constants contribute no variables, and function applications
  preserve the union of the variables in their immediate subterms.
]

Tracking how variables persist under substitution is the syntactic counterpart of the
semantic fact proved later in @ch02-prop-free-vars: satisfaction under @ch02-def-satisfies
depends only on the values assigned to free variables.

== Unique Readability <co7-sec-readability>

Applying @ch01-thm-recursion (extending #part-ref(<co5-thm-recursion>, [Part I Chapter
5's natural-number recursion theorem]) and #part-ref(<co5-def-structural-induction>,
[Part I Chapter 5's structural-induction and recursion principle])) to terms requires
verifying that the term constructors are free, i.e., that every term string parses
uniquely.

#theorem("Unique readability for terms")[
  Let $L$ be a language whose symbols are pairwise distinct and let $t$ be a term of
  $L$. Then the generating operations of @ch01-def-terms are injective on terms and have
  pairwise disjoint images: if $f (t_0, dots, t_(k-1)) = g (s_0, dots, s_(m-1))$ then
  $f = g$, $k = m$, and $t_i = s_i$ for all $i < k$.
] <ch01-thm-unique-readability>

*Proof strategy.* First use parenthesis balance to exclude proper term prefixes in a string of tokens. Then recover the argument list one term at a time from left to right.

#proof[
  Write $|u|$ for the length of a string $u$. Two auxiliary facts about terms are
  needed.

  _Auxiliary fact 1._ Every term has equally many left and right parentheses, and every
  initial segment of a term has at least as many left as right parentheses. Both are
  immediate inductions on the generating clauses: concatenating terms adds the counts,
  and the parentheses introduced by one application of a function symbol balance.

  _Auxiliary fact 2._ No term is a proper initial segment of another term. Regard each variable, constant and positive-arity function symbol as a single token, distinct from punctuation. A variable or constant has no nonempty proper prefix. For a term $f(t_0, dots, t_(k-1))$ with $k > 0$, the empty prefix and the prefix consisting only of $f$ are not terms. Every longer proper prefix includes the opening parenthesis after $f$ but not its matching closing parenthesis. Its remaining tokens are whole argument terms, commas, and possibly a prefix of the next argument. By Auxiliary fact 1 those tokens contribute a nonnegative parenthesis balance, so the prefix has strictly more left than right parentheses and is not a term.

  Now suppose $f (t_0, dots, t_(k-1)) = g (s_0, dots, s_(m-1))$. Comparing first
  symbols gives $f = g$ and hence $k = m$, since arity is part of a symbol. Deleting the
  common prefix and the final parenthesis, the two comma-separated lists of terms are
  equal as strings. Either $t_0 = s_0$, or one of them is a proper initial segment of
  the other; the second alternative is impossible by Auxiliary fact 2. Deleting the
  common $t_0 = s_0$ and the following comma and iterating, we obtain $t_i = s_i$ for
  every $i$.
]

The same parenthesis-balance and prefix argument proves unique readability for the
propositional formulas of @co1-def-formula. Combined with @ch01-thm-recursion,
unique readability makes `size`, `depth`, and `subst` well-defined functions on strings
and makes constructor decomposition unambiguous; in Lean's inductive types, constructor
injectivity corresponds to `var_inj`, `f_inj`, and `g_inj`, and disjointness of images
to `noConfusion`.

#reference-note[
  MLC Theorem 1.3.4 proves unique readability for arbitrary signatures by the same
  parenthesis-balance argument, and MLC Theorem 1.3.6 gives the analog for
  propositional formulas. The Lean module checks injectivity and disjointness only for
  one fixed signature rather than formalizing the general metatheorem.
]

Free generation fails once quantifiers are added and formulas are identified up to
renaming of bound variables: $(A, x) |-> forall x, A$ is no longer injective, because
distinct pairs $(R(x), x)$ and $(R(y), y)$ map to the same equivalence class. Every
recursive operation on formulas therefore must be defined on raw syntax first and proved
invariant under renaming, forcing the $alpha$-equivalence and capture-avoiding machinery
below.

== Formulas, Binding, and Substitution

Chapter 1 defines the formulas of $L$ (@ch01-def-formulas) and the recursion that
distinguishes free from bound occurrences (@ch01-def-free-vars); this section uses those
definitions and adds the syntactic operations on formulas. Whereas a term denotes an
element of a structure, a formula evaluates to a truth value under an assignment, and
quantifiers bind variables internally rather than leaving them to the assignment.

Equality has its own formation clause rather than belonging to $R$ because its
interpretation is fixed to identity across every structure (@ch01-def-equality). With
$=$ thus available, sentences express the axioms of a theory: in the group signature of
@ch01-ex-languages, associativity is expressed by
$
  forall x, forall y, forall z, "mul"("mul"(x, y), z) = "mul"(x, "mul"(y, z)).
$
The two-sided identity laws and the two-sided inverse laws are also sentences built solely
from $e$, $"mul"$, $"inv"$, quantifiers, and $=$.

Structural induction shows that $"vars"(t)$ and hence $"fv"(A)$ are always finite. A
single variable may have both free and bound occurrences in the same formula
(@ch01-ex-free-bound), so substitution must act on free occurrences only.

Naive textual replacement fails in the presence of binders: replacing $x$ by $y$ in
$exists y, (x < y)$ yields $exists y, (y < y)$, binding the inserted $y$ and turning
"$y$ has an element above it" into "some element exceeds itself".

#definition("Substitution with renaming")[
  The substitution $A[t\/x]$ is defined by recursion on the syntactic formula $A$:
  + $(s = t')[t\/x]$ is $(s[t\/x] = t'[t\/x])$, and similarly for relation symbols and
    for the propositional connectives, with $bot$ unchanged;
  + $(forall x, A)[t\/x] = forall x, A$;
  + $(forall y, A)[t\/x] = forall y, (A[t\/x])$ if $y != x$ and either $y$ is not a
    variable of $t$ or $x$ is not free in $A$;
  + $(forall y, A)[t\/x] = forall z, ((A[z\/y])[t\/x])$ if $y != x$, $y$ is a variable
    of $t$, $x$ is free in $A$, and $z$ is the first variable in the list
    $x_0, x_1, dots$ that occurs in neither $t$ nor $A$.

  The clauses for $exists$ are the same with $exists$ in place of $forall$.
] <ch01-def-substitution>

Clause 4 prevents capture by renaming the bound variable $y$ to a fresh $z$ before
substituting $t$. Because $A[z\/y]$ is not a strict subformula of $forall y, A$, this
is not structural recursion on $A$; it terminates by recursion on formula height, which
variable renaming preserves (MLC #("\u{00A7}")1.6), and is the syntactic operation required later by
@ch02-thm-substitution.

#recall("Equivalence relations and quotients")[
  By @co3-def-equivalence, @co3-def-quotient, and @co3-thm-quotient-universal, an operation defined on representatives descends to a well-defined map on equivalence classes if and only if it maps equivalent inputs to equivalent outputs.
]

Because the choice of fresh variable $z$ in clause 4 is arbitrary, raw syntax
distinguishes formulas that differ only in their bound variable names; quotienting by
bound-variable renaming yields $alpha$-equivalence.

#definition("Alpha equivalence")[
  The _$alpha$-equivalence_ relation $equiv_alpha$ is the smallest equivalence relation on syntactic formulas compatible with every formula-forming operation and identifying bound renamings:
  $
    y in.not op("fv")(A) &==> Q x, A equiv_alpha Q y, (A[y\/x]), \
    (A equiv_alpha A' and B equiv_alpha B') &==> (A star B) equiv_alpha (A' star B'), \
    A equiv_alpha A' &==> Q x, A equiv_alpha Q x, A',
  $
  for all $Q in \{forall, exists\}$ and $star in \{and, or, ->\}$.
] <ch01-def-alpha>

Following MLC #("\u{00A7}")1.6, from @ch01-def-formulas onward a "formula" such as $forall x, R(x)$
denotes the $equiv_alpha$-class of that syntactic expression. Operations defined on raw
syntax therefore require invariance checks: @ch01-prop-alpha-equiv verifies compatibility
for substitution, and the same syntactic quotient reappears for $lambda$-terms in Part III #part-ref(<ch07>, [Chapter 5]).

#proposition("Alpha equivalence is an equivalence relation")[
  The relation $equiv_alpha$ is reflexive, symmetric and transitive, and it is
  compatible with substitution: if $A equiv_alpha A'$ then $A[t\/x] equiv_alpha
  A'[t\/x]$ for all terms $t$ and variables $x$.
] <ch01-prop-alpha-equiv>

#proof-sketch[
  Reflexivity, symmetry, and transitivity hold immediately because @ch01-def-alpha defines $equiv_alpha$ as the smallest equivalence relation generated by the binder-renaming pairs and closed under formula constructors. For substitution compatibility, one verifies that the relation $A tilde A'$ defined by "$A[t\/x] equiv_alpha A'[t\/x]$ for all terms $t$ and variables $x$" is an equivalence relation compatible with all connectives and quantifiers and contains every renaming pair $forall y, B equiv_alpha forall z, (B[z\/y])$ ($z$ not free in $B$). We omit the routine constructor-compatibility induction on non-binder clauses and the formula-height induction verifying renaming composition $(B[z\/y])[w\/z] equiv_alpha B[w\/y]$ for fresh $w$ (see MLC #("\u{00A7}")1.6).
]

#example("Capture, and its avoidance")[
  In the language of arithmetic, let $A$ be $exists y, (x < y)$, so $A$ says that $x$ is not the greatest element. Substituting the closed term $0$ for $x$ uses Clause 3 of @ch01-def-substitution because $y$ does not occur in $0$: no renaming occurs, and $A[0\/x] = exists y, (0 < y)$.

  By contrast, substituting either $y$ or $y + 0$ for $x$ triggers Clause 4 because $x$ is free *inside* the scope of $exists y$ and $y$ occurs in the substituted term. Naive textual replacement of $x$ by $y + 0$ would yield $exists y, (y + 0 < y)$, capturing the free variable $y$ of $y + 0$: in $NN$, $exists y, (y + 0 < y)$ is false under every assignment, whereas the capture-avoiding substitution---which first renames the bound $y$ to a fresh $z$---yields $A[(y + 0)\/x] = exists z, (y + 0 < z)$, which is true under every assignment in $NN$. Likewise, substituting the bare variable $y$ gives $A[y\/x] = exists z, (y < z)$, whereas the naive result $exists y, (y < y)$ is false in every linear order. The two formulas are not $equiv_alpha$: $y$ is free in $exists z, (y < z)$ and $exists z, (y + 0 < z)$, whereas it is not free in $exists y, (y < y)$ or $exists y, (y + 0 < y)$.
] <ch01-ex-capture>

== The Propositional Language

Dropping terms and quantifiers removes variable binding altogether: the propositional
formulas of @co1-def-formula form a freely generated term algebra (requiring no quotient
by $equiv_alpha$), and validity is decidable by finite truth tables rather than
undecidable as in first-order logic. Negation, $top$, and $<->$ are the abbreviations of
@co1-def-formula; treating them so reduces the number of cases in every structural
induction without restricting expressive power. Functional completeness---which subsets of
connectives define all Boolean functions---is formalized in MLC Definition 3.1.16; for
syntax, @ch01-thm-unique-readability applied to the propositional grammar of
@co1-def-formula, read as a term algebra over $bot$, $and$, $or$, and $->$, already
establishes free generation.

#remark("The term-algebra view")[
  The set of propositional formulas is the term algebra over the set of propositional
  variables for the signature with one constant $bot$ and three binary function symbols
  $and$, $or$, $->$. This is why the same induction and recursion principles apply
  verbatim, and why the Lean module for this chapter and the one for the semantics
  material share the same shape. The view breaks down as soon as a language has binders, since a term
  algebra has no notion of a variable being captured.
]

== First-Order Logic: Quantifiers and Equality

First-order logic fixes a signature $L$ and takes the formulas of @ch01-def-formulas.
Its defining restriction is on quantification: $forall x$ and $exists x$ range solely
over elements of the structure's universe, not over subsets, relations, or functions on
that universe.

The symbol $=$ is the logical symbol of @ch01-def-equality: it is present in every
language and interpreted by the identity relation in every structure.

Under the alternative convention, a signature includes a binary relation symbol $E$
axiomatized as a congruence (reflexive, symmetric, transitive, and compatible with every
function and relation symbol); structures may then interpret $E$ by a non-identity
equivalence relation, forcing uniqueness statements to be relativized to $E$-classes
unless one quotients the universe. Treating $=$ as a built-in logical symbol (MLC #("\u{00A7}")4.1,
#("\u{00A7}")4.3) avoids repeating congruence axioms in every theory, forces $s = t$ to denote true
identity in $|M|$, and matches Lean's built-in `Eq` (`Eq.refl`, `Eq.symm`, `Eq.trans`,
and congruence lemmas). The trade-off is that equality-free fragments must be isolated
by syntactic restriction rather than by omitting a signature symbol (MLC #("\u{00A7}")4.4).

The same derived-connective convention as in Chapter 1 applies here: $not$, $top$, and
$<->$ are the abbreviations of @co1-def-formula, and no separate clause is needed for
them in @ch01-def-formulas. Quantifiers and equality add two further abbreviations rather
than new primitives: $exists! x, A$ abbreviates
$exists x, (A and forall y, (A[y/x] -> y = x))$, where $y != x$ is fresh for $A$.
The notation $forall x in S, A$ abbreviates $forall x, (x in S -> A)$ when the language has a membership predicate.

== Propositional Semantics

Truth assignments and their extension to formulas are defined in
@co1-def-truth-assignment; write $A^v$ for the value of $A$ under $v$. Satisfiability,
validity, and consequence for the propositional fragment are the notions of
@co1-def-tautology, @co1-def-equivalence, and @co1-def-argument-validity. Unique
readability (@ch01-thm-unique-readability) ensures that the truth conditions determine
$A^v$ uniquely, and the results below record what the semantics needs from the syntax.

The same evaluation recursion defines the finite set $op("vars")(A)$ of variables
occurring in $A$; the lemma below shows that $A^v$ depends only on the restriction of
$v$ to $op("vars")(A)$, reducing validity of a single formula to finitely many
truth-table rows.

#lemma("Evaluation depends only on occurring variables")[
  Let $v$ and $w$ be truth assignments and let $A$ be a propositional formula. If
  $v(P) = w(P)$ for every variable $P$ occurring in $A$, then $A^v = A^w$.
] <ch02-lem-eval-ext>

#proof[
  Induct on $A$. For a variable $P$ the hypothesis gives $P^v = v(P) = w(P) = P^w$; for
  $bot$ both sides are $0$. For $A = (B and C)$ the variables of $A$ are those of $B$
  together with those of $C$, so the hypothesis restricts to both, the induction
  hypothesis gives $B^v = B^w$ and $C^v = C^w$, and the clause for $and$ yields
  $A^v = A^w$. The cases $or$ and $->$ are the same.
]

This is MLC Proposition 3.1.2; the Lean module below proves the weaker extensionality
statement `eval_ext`, assuming agreement on every variable rather than only on
$op("vars")(A)$.

The Lean region below encodes the truth definition of @co1-def-truth-assignment for a
three-variable language. Because $not A$ is defined as the abbreviation $A -> bot$,
proving `satisfies_neg_iff` proceeds by case analysis on the Boolean value of `eval`
rather than by a primitive negation clause.

#lean-source("/lean/Foundations/FormalLanguages.lean", "ch02-satisfies")
#lean-snippet("/lean/Foundations/FormalLanguages.lean", "ch02-satisfies")

Besides `eval`, `Satisfies`, and `satisfies_neg_iff`, the Lean file verifies the
clauses for $and$, $or$, and $->$ (`satisfies_conj_iff`, `satisfies_disj_iff`,
`satisfies_impl_iff`) and the extensionality lemma `eval_ext` corresponding to
@ch02-lem-eval-ext. As with the syntax module earlier in @co7, these declarations check
one fixed finite vocabulary rather than formalizing general propositional semantics.

== Structures for First-Order Languages

At the first-order level the role of the truth assignment is played by two objects: a
structure, which interprets the non-logical vocabulary once and for all, and a variable
assignment, which supplies values for the free variables.

#definition("Structure for a language")[
  Let $L = (F, R, a)$ be a signature. An _$L$-structure_ (also called a _model_ of $L$) is a pair $M = (|M|, I)$ with nonempty universe $|M| != emptyset$ such that $I$ interprets every symbol of $L$:
  $
    f in F, thin a(f) = k &==> f^M : |M|^k -> |M|, \
    R_0 in R, thin a(R_0) = k &==> R_0^M subset.eq |M|^k.
  $
  A $0$-ary function symbol is interpreted by an element $c^M in |M|$; a $0$-ary relation symbol by a truth value.
] <ch02-def-structure>

Requiring $|M|$ to be nonempty makes $forall x, A -> exists x, A$ valid and allows
quantifier rules without nonemptiness side conditions (matching MLC's convention).
Interpreting a $k$-ary relation symbol as a subset $R_0^M subset.eq |M|^k$ rather than
a truth-valued function turns atomic satisfaction in @ch02-def-satisfies directly into
set membership.

#example("Three structures")[
  The language of groups is interpreted by any group: $|M|$ is the carrier, $1^M$ the
  identity, $dot^M$ the multiplication, $op("inv")^M$ the inverse operation. The
  language of graphs is interpreted by a graph: $|M|$ is the vertex set and $E^M$ the
  edge relation. The language of arithmetic is interpreted by
  $NN = (NN, 0, s, +, dot, <)$ with the standard operations. The same signature also
  admits nonstandard models, a consequence of compactness established in @co8.
] <ch02-ex-structures>

#definition("Assignment, and term denotation")[
  Let $M$ be an $L$-structure. An _assignment_ in $M$ is a function
  $sigma : "Var" -> |M|$ from the set of variables to the universe. For an assignment
  $sigma$, a variable $x$, and $a in |M|$, the assignment $sigma[x -> a]$ agrees with
  $sigma$ except that it maps $x$ to $a$. The _denotation_ $t^(M, sigma)$ of a term $t$
  is defined by recursion on $t$:
  + $x^(M, sigma) = sigma(x)$;
  + $c^(M, sigma) = c^M$ for a constant symbol $c$;
  + $f (t_0, dots, t_(k-1))^(M, sigma) = f^M (t_0^(M, sigma), dots,
    t_(k-1)^(M, sigma))$.
] <ch02-def-term-denotation>

By @ch01-thm-unique-readability and @ch01-thm-recursion, these clauses determine
$t^(M, sigma)$ uniquely for every term $t$. Carrying both $M$ and $sigma$ in the
superscript (sometimes abbreviated $t^sigma$ when $M$ is fixed) separates the fixed
interpretation of signature symbols from the variable assignment, which changes inside
quantifier clauses below.

#example("Denotation in the natural numbers")[
  Let $M = (NN, 0, s, +, dot, <)$ and let $sigma$ map $x$ to $3$ and $y$ to $5$. Then
  $s(s(x))^(M, sigma) = 5$, $(x + y)^(M, sigma) = 8$, and
  $(x dot s(y))^(M, sigma) = 18$. If $sigma'$ is $sigma[x -> 7]$, then
  $x^(M, sigma') = 7$ while $y^(M, sigma') = 5$: $sigma'$ changes the value of $x$ only.
] <ch02-ex-denotation>

== The Satisfaction Relation

Tarski's satisfaction relation $M models_sigma A$ is defined in the metatheory by
recursion on raw syntactic formulas, because $equiv_alpha$-classes are not freely
generated; invariance under bound-variable renaming is verified afterwards so that the
relation descends to formulas modulo $equiv_alpha$.

#definition("Satisfaction (Tarski)")[
  Let $L$ be a signature, $M$ an $L$-structure, $sigma$ an assignment in $M$, $A, B$ formulas, and $s, t$ terms. Then $M models_sigma A$ is defined by recursion on raw syntactic formulas:
  $
    M models_sigma (s = t) &<=> s^(M, sigma) = t^(M, sigma), \
    M models_sigma R_0 (t_0, dots, t_(k-1)) &<=> \
    &quad quad (t_0^(M, sigma), dots, t_(k-1)^(M, sigma)) in R_0^M, \
    M models_sigma bot &quad "never holds", \
    M models_sigma (A and B) &<=> (M models_sigma A and M models_sigma B), \
    M models_sigma (A or B) &<=> (M models_sigma A or M models_sigma B), \
    M models_sigma (A -> B) &<=> (M models_sigma A ==> M models_sigma B), \
    M models_sigma (forall x, A) &<=> forall a in |M|, (M models_(sigma[x -> a]) A), \
    M models_sigma (exists x, A) &<=> exists a in |M|, (M models_(sigma[x -> a]) A).
  $
] <ch02-def-satisfies>

Three consequences of the clauses distinguish Tarski semantics from alternatives.
Because implication is classical material implication and $forall$ ranges over all of
$|M|$, every instance of excluded middle holds in every structure (whereas intuitionistic
Kripke semantics alters both clauses). Because $M models_sigma A$ is a metatheoretic
relation on $(M, sigma, A)$ rather than a formula of $L$, truth is external to the
object language. Finally, interpreting free variables through $sigma$ means that an
open formula has no truth value in $M$ independently of an assignment, as
@ch02-ex-satisfies shows.

#example("Evaluating a formula in a structure")[
  Let $M = (NN, <)$ and let $x$ be assigned the value $0$. Then
  $M models_sigma exists y, (y < x)$ is false: no natural number is below $0$. If
  $sigma$ assigns $3$ to $x$, the same formula is true, witnessed by $y = 0$. The
  sentence $forall x, exists y, (y < x)$ is false in $M$, since its negation holds at
  $x = 0$; and it is true in $(ZZ, <)$.
] <ch02-ex-satisfies>

The definition above is the "assignment" version. MLC also describes an equivalent
"Henkin constant" version, in which the language is expanded by a constant for every
element of the universe and only sentences are evaluated; the two agree on sentences,
and the equivalence is Exercise 5.1.1 of MLC #("\u{00A7}")5.1. We use the assignment version
throughout, because it makes the substitution lemma below statable without expanding the
language.

For sentences, the assignment plays no role. Write $M models phi$ for "$M models_sigma
phi$ for some (equivalently, every) assignment $sigma$", which is well defined by the
next result.

#proposition("Only free variables matter")[
  Let $M$ be a structure and let $sigma, tau$ be assignments that agree on
  $op("fv")(A)$. Then $M models_sigma A$ iff $M models_tau A$. In particular, for a
  sentence $phi$ the truth value of $M models phi$ does not depend on the assignment.
] <ch02-prop-free-vars>

#proof-sketch[
  Prove simultaneously, by induction on terms and formulas, that $t^(M, sigma) =
  t^(M, tau)$ for every term all of whose variables lie in the common domain of
  agreement, and that $M models_sigma A$ iff $M models_tau A$ whenever $sigma$ and $tau$
  agree on $op("fv")(A)$. The universal quantifier case is the decisive one: $sigma$ and
  $tau$ agree on $op("fv")(forall x, A) = op("fv")(A)$ without ${x}$, so for any
  $a in |M|$ the assignments $sigma[x -> a]$ and $tau[x -> a]$ agree on $op("fv")(A)$,
  and the induction hypothesis applies. We omit the routine base cases for variables and
  constants, the function-application step for terms, the atomic equality and relation
  steps, the propositional connective steps, and the symmetric existential-quantifier
  step left to @ch02-exer-free-vars (MLC #("\u{00A7}")5.1).
]

The substitution lemma converts syntactic substitution (@ch01-def-substitution) into an
assignment update and is the step that validates the quantifier instantiation rules in
soundness proofs.

#theorem("Substitution lemma")[
  Let $M$ be a structure, $sigma$ an assignment, $x$ a variable, $s, t$ terms, and $A$ a
  formula. Put $a = s^(M, sigma)$.
  + $t[s\/x]^(M, sigma) = t^(M, sigma[x -> a])$;
  + $M models_sigma A[s\/x]$ iff $M models_(sigma[x -> a]) A$.
] <ch02-thm-substitution>

*Proof strategy.* Prove the term identity (1) first by structural induction on $t$, then prove the formula equivalence (2) by induction on formula height using (1) at atomic formulas. At a quantifier $forall y, B$ with $y != x$, the updated assignments $sigma[y -> b]$ and $sigma[x -> a]$ commute, and capture-avoidance renaming preserves truth via $alpha$-invariance.

#proof[
  Part 1 is an induction on the term $t$. For a variable $y$: if $y = x$ then
  $y[s\/x] = s$ and $y^(M, sigma[x -> a]) = a = s^(M, sigma)$; if $y != x$ then
  $y[s\/x] = y$ and $y^(M, sigma[x -> a]) = sigma(y) = y^(M, sigma)$. A constant is
  unchanged on both sides. For $t = f (t_0, dots, t_(k-1))$ both sides are obtained by
  applying $f^M$ to the values of the $t_i$, and the induction hypothesis identifies
  them componentwise.

  Part 2 is an induction on formula height, uniformly in the assignment, the term substituted, and the variable; part 1 is used in the atomic cases.
  For $A = bot$ both sides are false. For $A = (s' = t')$ the claim is that
  $s'[s\/x]^(M, sigma) = t'[s\/x]^(M, sigma)$ iff
  $s'^(M, sigma[x -> a]) = t'^(M, sigma[x -> a])$, which is part 1 applied to $s'$ and
  $t'$. The relation-symbol case is the same. The propositional cases follow from the
  induction hypothesis without further work.

  For $A = forall y, B$ there are two cases. If $y = x$, then $A[s\/x] = A$, and the
  right-hand side is $M models_(sigma[x -> a]) forall x, B$, which holds iff
  $M models_((sigma[x -> a])[x -> b]) B$ for all $b$; since $(sigma[x -> a])[x -> b] =
  sigma[x -> b]$, this is the same as $M models_sigma forall x, B$. If $y != x$, the
  if $x$ is not free in $B$, substitution changes nothing and the two assignments
  agree on the free variables of $forall y, B$. If $x$ is free in $B$ and $y$
  does not occur in $s$, then for every $b in |M|$,
  $M models_(sigma[y -> b]) B[s/x]$ iff, by the induction hypothesis,
  $M models_((sigma[y -> b])[x -> a]) B$: the value of $s$ is still $a$. Since
  $x != y$, the assignment updates commute, yielding $M models_(sigma[x -> a]) forall y, B$.
  In the remaining case rename $y$ to the fresh $z$ specified by the substitution
  rule. Applying the induction hypothesis to $B$ with substitution $[z/y]$ shows
  that $forall z, B[z/y]$ is satisfied under exactly the same assignments as $forall y, B$:
  at a value $b$ for $z$, the resulting assignment changes $y$ to $b$ and only
  additionally changes the fresh variable $z$, which is not free in $B$. The
  renamed body has the same height as $B$ and $z$ does not occur in $s$, so the
  preceding no-capture computation applies to that body. The existential case
  has the same assignment calculations, using a witness rather than all values.
]

  The same calculation for a fresh bound-variable renaming proves invariance of
  satisfaction under $alpha$-equivalence: if the target variable is absent only
  from the free variables of the body, the additional assignment update still
  does not affect satisfaction, by @ch02-prop-free-vars.

== Validity, Satisfiability, and Consequence

#definition("Models, validity, satisfiability, consequence")[
  Let $L$ be a signature, $T$ a set of sentences of $L$, $phi$ a sentence, and $M$ an $L$-structure (with quantifiers over $M$ below ranging over all $L$-structures):
  + $M$ is a _model_ of $T$, written $M models T$, if every sentence in $T$ holds in $M$:
    $ M models T quad <=> quad forall psi in T, (M models psi). $
  + $phi$ is _satisfiable_ if $exists M, (M models phi)$; $T$ is satisfiable if $exists M, (M models T)$.
  + $phi$ is _valid_, written $models phi$, if it holds in every $L$-structure:
    $ models phi quad <=> quad forall M, (M models phi). $
  + $phi$ is a _logical consequence_ of $T$, written $T models phi$, if every model of $T$ is a model of $phi$:
    $ T models phi quad <=> quad forall M, (M models T ==> M models phi). $
] <ch02-def-fol-semantics>

These are MLC Definition 5.1.1. When $T$ is empty, $T models phi$ is exactly $models
phi$; when $T$ is a singleton ${psi}$, we write $psi models phi$. The definition is
stated for sentences so that no assignment is needed. An open formula is valid
exactly when its universal closure is valid, but it is satisfiable exactly when
its existential closure is satisfiable. For consequence between open formulas, use
a single assignment for the premises and conclusion; with finitely many premises
this amounts to taking the universal closure of the entire implication.

#proposition("Elementary properties of consequence")[
  Let $T, T'$ be sets of sentences and $phi$ a sentence.
  + $T models phi$ iff $T union {not phi}$ is unsatisfiable.
  + $models phi$ iff ${not phi}$ is unsatisfiable.
  + $T models phi$ iff every model of $T$ is a model of $phi$; equivalently, iff
    $op("Mod")(T) subset.eq op("Mod")({phi})$.
  + If $T models phi$ and $T subset.eq T'$, then $T' models phi$.
] <ch02-prop-consequence-basics>

#proof[
  All four are immediate from the definitions; we do the first and leave the others,
  which are the same kind of unfolding. Suppose $T models phi$, and let $M$ be a model
  of $T union {not phi}$. Then $M models T$, so $M models phi$; and $M models not phi$
  means $M models (phi -> bot)$, that is, $M models phi$ fails. Contradiction. Suppose
  conversely that $T union {not phi}$ is unsatisfiable, let $M$ be a model of $T$, and
  suppose $M$ does not satisfy $phi$. Then $M models not phi$, so $M$ is a model of
  $T union {not phi}$, which is impossible. Hence $M models phi$.
]

Although $T$ may be infinite, the compactness theorem (proved in @co8; MLC Theorem
5.5.2) reduces consequence to finite subsets: if $T models phi$ then $T_0 models phi$
for some finite $T_0 subset.eq T$, or equivalently $T$ is satisfiable whenever every
finite subset of $T$ is (@ch02-exer-unsat).

With Tarski satisfaction fixed, the propositional notion of equivalence (@co1-def-equivalence) extends directly to arbitrary first-order formulas---including open formulas---and justifies syntactic normal forms such as moving all quantifiers to the front.

#definition("Logical equivalence of first-order formulas")[
  Two first-order formulas $phi$ and $psi$ of $L$ are _logically equivalent_, written $phi equiv psi$, if they agree in every $L$-structure $M$ under every assignment $sigma$ in $M$:
  $ phi equiv psi quad <=> quad forall M, forall sigma, (M models_sigma phi <=> M models_sigma psi). $
] <co7-def-fol-equivalence>

#example("Pulling quantifiers across connectives")[
  Suppose $x in.not op("fv")(B)$. Then $forall x, (A and B) equiv ((forall x, A) and B)$ and $exists x, (A or B) equiv ((exists x, A) or B)$: in any structure $M$, @ch02-prop-free-vars guarantees that the truth of $B$ under $sigma[x -> a]$ does not depend on $a$, while nonemptiness of $|M|$ (@ch02-def-structure) supplies an element $a_0 in |M|$ whenever we pass from $M models_sigma B$ to $M models_sigma exists x, (A or B)$. Dropping nonemptiness would break $exists x, B equiv B$, while dropping $x in.not op("fv")(B)$ breaks $(forall x, A(x)) and B(x) equiv forall x, (A(x) and B(x))$.
] <co7-ex-prenex-pullout>

#theorem("Prenex normal form")[
  For every first-order formula $phi$, there are $n in NN$, pairwise distinct
  variables $x_1,...,x_n$, quantifiers $Q_1,...,Q_n$, and a
  quantifier-free formula $theta$ such that
  $
    phi equiv Q_1 x_1, dots, Q_n x_n, theta.
  $
  Each $Q_i$ is either $forall$ or $exists$. The prefix variables are chosen
  fresh, so the prenex formula has the same free variables as $phi$.
] <co7-thm-prenex-normal-form>

*Proof strategy.* Proceed in two clean stages: first eliminate $->$ and $<->$ and prove by a simultaneous structural induction on $psi$ that both $psi$ and $not psi$ are equivalent to negation-normal formulas built from literals with $and$, $or$, $forall$, and $exists$; then induct on formula structure modulo $alpha$-renaming (@ch01-def-alpha) to pull quantifiers outward across $and$ and $or$ over nonempty domains.

#proof[
  Notice from @ch02-def-satisfies that $(A <-> B) equiv ((A -> B) and (B -> A))$ and $(A -> B) equiv (not A or B)$, and that logical equivalence $equiv$ is a congruence for $not$, $and$, $or$, $forall x$, and $exists x$, because each satisfaction clause depends only on the truth values of immediate subformulas across structures and assignments.

  _Stage 1: Negation normal form._ Call a formula _negation-normal_ if it is built from literals (atomic formulas, $bot$, and their negations) using only $and$, $or$, $forall$, and $exists$. By @ch02-def-satisfies, for all formulas $A, B$ and variables $x$ we have the De Morgan and quantifier-negation laws
  $ not not A equiv A, quad not (A and B) equiv (not A or not B), quad not (A or B) equiv (not A and not B), $
  $ not (forall x, A) equiv (exists x, not A), quad not (exists x, A) equiv (forall x, not A), $
  together with $not (A -> B) equiv (A and not B)$. Expanding biconditionals first, we prove simultaneously by structural induction on $psi$ that both $psi$ and $not psi$ are equivalent to negation-normal formulas with the same free variables. For atomic formulas and $bot$, both $psi$ and $not psi$ are already literals. For $psi = A and B$, the induction hypothesis gives negation-normal equivalents $A', B'$ for $A, B$ and $(not A)', (not B)'$ for $not A, not B$; then $A' and B'$ serves for $A and B$ and $(not A)' or (not B)'$ serves for $not (A and B)$. The cases $psi = A or B$ and $psi = A -> B$ follow identically from $(not A)' or B'$ and $A' and (not B)'$. For $psi = forall x, A$, $forall x, A'$ serves for $psi$ and $exists x, (not A)'$ serves for $not psi$; the case $psi = exists x, A$ is dual. Applying this to $phi$ yields a negation-normal equivalent $phi'$ with $op("fv")(phi') = op("fv")(phi)$.

  _Stage 2: Pulling quantifiers to the front._ First check from @ch02-def-satisfies, @ch02-prop-free-vars, and nonemptiness of every universe $|M|$ (@ch02-def-structure) that whenever $x in.not op("fv")(B)$:
  $ forall x, (A and B) equiv ((forall x, A) and B), quad exists x, (A and B) equiv ((exists x, A) and B), $
  $ forall x, (A or B) equiv ((forall x, A) or B), quad exists x, (A or B) equiv ((exists x, A) or B), $
  and likewise with $B$ on the left by commutativity of $and$ and $or$. (Each verification parallels @co7-ex-prenex-pullout: for example, $M models_sigma (exists x, A) and B$ holds iff some $a in |M|$ satisfies $M models_(sigma[x -> a]) A$ while $M models_sigma B$, which by @ch02-prop-free-vars equals $M models_(sigma[x -> a]) B$, and similarly for the universal laws since $|M|$ is nonempty.)

  Now prove by induction on formula height on a negation-normal formula $psi$ that for every finite set $V$ of variables, $psi$ is logically equivalent to a prenex formula $Q_1 x_1 dots Q_n x_n, theta$ with $op("fv")(Q_1 x_1 dots Q_n x_n, theta) = op("fv")(psi)$ whose prefix variables $x_1, dots, x_n$ are pairwise distinct and disjoint from $V union op("fv")(psi)$. If $psi$ is a literal, $n = 0$ suffices. If $psi = Q x, A$, pick a fresh variable $y in.not V union op("fv")(psi)$ and let $A_1 = A[y\/x]$; by $alpha$-equivalence (@ch01-def-alpha) and @ch02-thm-substitution, $Q x, A equiv Q y, A_1$, and applying the induction hypothesis to $A_1$ with forbidden set $V union {y}$ (noting $A_1$ has the same height as $A$) yields $A_1 equiv Q_1 x_1 dots Q_n x_n, theta$ with $y$ distinct from $x_1, dots, x_n$, giving $Q y, Q_1 x_1 dots Q_n x_n, theta$.

  Finally, if $psi = A star B$ with $star in {and, or}$, apply the induction hypothesis to $A$ with forbidden set $V union op("fv")(B)$ to obtain $A equiv Q_1 x_1 dots Q_m x_m, theta_1$, and then to $B$ with forbidden set $V union op("fv")(A) union {x_1, dots, x_m}$ to obtain $B equiv Q'_1 y_1 dots Q'_k y_k, theta_2$. Because none of $x_1, dots, x_m$ is free in $B$ and none of $y_1, dots, y_k$ is free in $theta_1$, induction on $m + k$ applies the pull-out laws above $m$ times on the left and $k$ times on the right to yield
  $ A star B equiv Q_1 x_1 dots Q_m x_m Q'_1 y_1 dots Q'_k y_k, (theta_1 star theta_2), $
  where $theta_1 star theta_2$ is quantifier-free, the prefix variables are pairwise distinct and disjoint from $V union op("fv")(psi)$, and free variables are preserved. Setting $psi = phi'$ and $V = emptyset$ completes the proof.
]

== Theories, Axiom Systems, and Model Classes

#definition("Theory, model class, axiomatization")[
  Let $L$ be a signature. A _theory_ in $L$ is a set $T$ of sentences of $L$. The _model class_ of $T$ is
  $
    op("Mod")(T) = \{M : M "is an" L "-structure and" M models T\},
  $
  and the _theory of_ a structure $M$ is $op("Th")(M) = \{phi : M models phi\}$. A class $K$ of $L$-structures is _elementary_ (or _axiomatizable_) if $exists T, (K = op("Mod")(T))$. A theory $T$ is _complete_ if for every sentence $phi$, exactly one of $phi$ and $not phi$ lies in $T$:
  $
    T "is complete" quad <=> quad forall phi, (phi in T <=> (not phi) in.not T).
  $
] <ch02-def-theory>

#proposition("Theories and their model classes")[
  Let $T$ be a theory and $M$ a structure.
  + $op("Th")(M)$ is closed under consequence: if $op("Th")(M) models phi$ then
    $phi in op("Th")(M)$.
  + $T models phi$ iff $op("Mod")(T) subset.eq op("Mod")({phi})$.
  + $op("Mod")(op("Th")(M))$ is the class of structures elementarily equivalent to $M$,
    that is, the structures satisfying exactly the same sentences as $M$.
  + If $T$ is satisfiable then $op("Mod")(T)$ is nonempty, and conversely.
] <ch02-prop-theories>

#proof[
  For the first claim, $op("Th")(M) models phi$ means that every model of
  $op("Th")(M)$ satisfies $phi$; but $M$ is a model of $op("Th")(M)$, so $M models phi$,
  that is, $phi in op("Th")(M)$. The second claim is the definition of $models$
  unfolded: every model of $T$ satisfies $phi$ exactly when the model class of $T$ is
  contained in that of ${phi}$. For the third, $N$ is a model of $op("Th")(M)$ iff every
  sentence true in $M$ is true in $N$; since $op("Th")(M)$ contains $phi$ or $not phi$
  for each sentence $phi$ (but not both), this says that $M$ and $N$ agree on every
  sentence. The fourth claim is the definition of satisfiability.
]

#example("Groups as a theory")[
  In the language of groups, the class of groups is axiomatized by the universal
  closures of the three equations $x dot (y dot z) = (x dot y) dot z$,
  $x dot 1 = x$, and $x dot op("inv")(x) = 1$. The resulting theory $T_"grp"$ is not
  complete: the sentence $forall x, forall y, (x dot y = y dot x)$ is true in some
  models of $T_"grp"$ and false in others, so neither it nor its negation is a
  consequence of $T_"grp"$. This is the model-theoretic face of the fact that the group
  axioms do not settle commutativity.
] <ch02-ex-groups-theory>

Restricting the ambient class of structures---for instance to finite groups
rather than all $L$-structures---changes the relation $T models phi$, because fewer
countermodels are admitted. Switching from classical to intuitionistic satisfaction
clauses likewise alters the set of valid sentences. MLC #("\u{00A7}")5.6 develops the model theory
of unrestricted $L$-structures, including compactness and nonstandard models.


== Homomorphisms and Isomorphisms of Structures <co7-sec-homomorphisms>

#recall("Group homomorphisms and isomorphisms")[
  By @co6-def-homomorphism, @co6-def-isomorphism, and @co6-thm-isomorphism-invariance, a group homomorphism preserves the identity and operation, an isomorphism is a bijective homomorphism (whose inverse is automatically a homomorphism), and isomorphic groups satisfy the exact same equations.
]

Homomorphisms of arbitrary $L$-structures generalize both monotone maps (Chapter 4) and group
homomorphisms (Chapter 6), with an essential difference when $R$ is nonempty: a bijective
homomorphism automatically reflects functions, but it can still map non-related tuples to related
ones, so isomorphism requires relation reflection in addition to bijectivity.

#definition("Homomorphism")[
  Let $M$ and $N$ be $L$-structures. A _homomorphism_ $h:M -> N$ is a function $h:|M| -> |N|$ preserving every function and relation symbol: for every $n$-ary $f in F$, every $n$-ary $R_0 in R$, and all $a_1, dots, a_n in |M|$,
  $
    h(f^M (a_1, dots, a_n)) &= f^N (h(a_1), dots, h(a_n)), \
    (a_1, dots, a_n) in R_0^M &==> (h(a_1), dots, h(a_n)) in R_0^N.
  $
  The function condition for arity $0$ says that constants are preserved. Relation preservation is one-way in general; a homomorphism need not be injective and need not reflect relations.
] <co7-def-homomorphism>

#example("A bijective homomorphism that is not an isomorphism")[
  In the language of directed graphs (one binary relation symbol $E$, no function symbols), let $M$ have vertices ${0, 1}$ and no edges ($E^M = emptyset$), and let $N$ have vertices ${a, b}$ and the single edge $E^N = {(a, b)}$. The bijection $h(0) = a$, $h(1) = b$ is a homomorphism vacuously because $E^M$ contains no edges, yet $(h(0), h(1)) in E^N$ while $(0, 1) in.not E^M$: $h$ fails to reflect $E$, and its inverse map $h^(-1)$ fails to preserve edges.
] <co7-ex-bij-hom-not-iso>

#definition("Embedding")[
  An _embedding_ $h:M -> N$ is an injective homomorphism (@co7-def-homomorphism) that also reflects every relation: $h$ satisfies
  $
    &forall a, b in |M|, quad (h(a) = h(b) ==> a = b), \
    &forall R_0 in R, forall a_1, dots, a_n in |M|, \
    &quad quad ((a_1, dots, a_n) in R_0^M <=> (h(a_1), dots, h(a_n)) in R_0^N),
  $
  where $n = a(R_0)$ is the arity of $R_0$.
] <co7-def-embedding>

Requiring reflection turns one-way preservation into a biconditional on tuples from $|M|$. When $R = emptyset$ (purely algebraic signatures such as groups or monoids), every injective homomorphism is already an embedding; when $R != emptyset$, reflection is precisely what ensures that $h$ identifies $M$ with the induced substructure on its image and makes bijective embeddings coincide with isomorphisms.

#definition("Isomorphism")[
  An _isomorphism_ of $L$-structures is a bijective homomorphism $h : M -> N$ whose inverse $h^(-1) : N -> M$ is also a homomorphism; equivalently, $h$ is a bijective embedding (@co7-def-embedding). Such a map reflects relations because its inverse preserves them, and conversely a bijective embedding has a homomorphic inverse because operation preservation transfers through the bijection and relation preservation by $h^(-1)$ follows from reflection. We write $M tilde.equiv N$ when such an isomorphism exists:
  $
    M tilde.equiv N quad <=> quad exists h : M -> N, (h "is a bijective embedding").
  $
] <co7-def-isomorphism>

#example("Structure-preserving maps")[
  In the group signature, a homomorphism preserves multiplication, the identity constant, and the
  inverse operation. For directed graphs, a homomorphism is a map of vertices that sends every edge
  to an edge, but it may send nonedges to edges. An embedding must preserve and reflect the edge
  relation, so it identifies its source with the induced graph on its image.
] <co7-ex-homomorphisms>

#theorem("Homomorphisms compose")[
  If $h:M -> N$ and $k:N -> P$ are homomorphisms of $L$-structures, then $k compose h:M -> P$ is a
  homomorphism. Identity functions are also homomorphisms.
] <co7-thm-hom-composition>

#proof[
  Let $f$ be an $n$-ary function symbol and $a_1,dots,a_n in |M|$. Preservation by $h$ and $k$
  gives
  $
    (k compose h)(f^M (a_1,dots,a_n))
      &= k(f^N (h(a_1),dots,h(a_n))) \
      &= f^P (k(h(a_1)),dots,k(h(a_n))).
  $
  This is the function-preservation condition for $k compose h$. If $(a_1,dots,a_n) in R^M$, then $h$
  maps this tuple into $R^N$, and $k$ maps its image into $R^P$. Hence relations are preserved as
  well. An identity function commutes with
  every interpreted operation and sends each relation tuple to itself, so it is a homomorphism.
] <co7-proof-hom-composition>

#theorem("Isomorphisms preserve sentence truth")[
  If $h:M -> N$ is an isomorphism, then for every $L$-sentence $phi$,
  $
    M models phi <=> N models phi.
  $
] <co7-thm-iso-invariance>

*Proof strategy.* Lift $h$ from elements to arbitrary terms by showing $h(t^(M, sigma)) = t^(N, h compose sigma)$ via induction on $t$; then prove $M models_sigma psi <=> N models_(h compose sigma) psi$ by structural induction on $psi$, using injectivity of $h$ for equality atoms, relation preservation and reflection for relation atoms, and bijectivity of $h$ to match witnesses across quantifiers.

#proof[
  Fix an assignment $sigma$ in $M$ and form the assignment $h compose sigma$ in $N$. We
  first prove by induction on a term $t$ that
  $
    h(t^(M,sigma)) = t^(N,h compose sigma).
  $
  For a variable this is the definition of $h compose sigma$. For a constant it is preservation of that
  nullary function symbol. If $t=f(t_1,dots,t_n)$, the induction hypotheses identify the values of
  each subterm after applying $h$, and preservation of $f$ gives the displayed equality.

  We now induct on a formula $psi$ to prove
  $M models_sigma psi$ if and only if $N models_(h compose sigma) psi$. For an equality atom, the term result and
  injectivity of $h$ show that the two denotations are equal in $M$ exactly when their images are
  equal in $N$. For a relation atom, the same term result and the preservation-and-reflection
  condition for an embedding give the equivalence. The clause for $bot$ and the clauses for the
  connectives preserve equivalence directly.

  For $forall x, psi$, as $a$ ranges over $|M|$, $h(a)$ ranges over all of $|N|$ because $h$ is
  bijective, and $h compose (sigma[x -> a]) = (h compose sigma)[x -> h(a)]$. The induction hypothesis therefore
  identifies the truth of the body for every possible value on either side, proving the universal
  case. The same correspondence of values proves the existential case by matching witnesses. Thus
  satisfaction agrees for every formula under corresponding assignments. If $phi$ is a sentence,
  its truth is independent of the chosen assignment, so the asserted equivalence follows.
] <co7-proof-iso-invariance>

Separating syntax from its interpretations completes the semantic half of first-order logic: unique readability enables recursion on terms, $alpha$-equivalence quotients out bound-variable names while capture-avoiding substitution preserves meaning, and Tarski satisfaction characterizes truth in structures up to isomorphism. Nothing in this chapter yet supplies finite derivations for semantic consequences $T models phi$; @co8 constructs deductive calculi and proves them sound, complete, and compact.

#key-idea[
  Free generation and unique readability (@ch01-thm-recursion, @ch01-thm-unique-readability) justify recursive definitions on terms, whereas quantifiers break free generation and force defining substitution and Tarski satisfaction (@ch01-def-substitution, @ch02-def-satisfies) on raw syntax before checking invariance under $alpha$-equivalence (@ch01-def-alpha) and variable updates (@ch02-thm-substitution). With semantic consequence $T models phi$ (@ch02-def-fol-semantics), prenex normal form (@co7-thm-prenex-normal-form), and isomorphism invariance (@co7-thm-iso-invariance) in place, @co8 turns to finite derivations and the completeness bridge between $tack.r$ and $models$.
]

== Exercises

#exercise("Terms and formulas in a small signature")[
  Let $L$ have function symbols $c$ of arity $0$, $f$ of arity $1$, $g$ of arity $2$,
  and relation symbols $P$ of arity $1$, $R$ of arity $2$. (a) Write down three distinct
  terms of $L$ and compute their size and depth. (b) Write down two formulas, one
  atomic and one containing a quantifier, and list the free variables of each.
] <ch01-exer-terms>

#exercise("Two size bounds")[
  Recall from @ch01-prop-size-depth that $"depth"(t) + 1 <= "size"(t)$.
  (a) Show that equality holds exactly for the terms in which every function symbol
  has arity at most $1$, and conclude that the inequality is strict exactly when $t$
  contains a symbol of arity at least $2$.
  (b) Suppose every function symbol of the signature has arity at most $2$ and the
  signature contains at least one binary function symbol. Prove
  $"size"(t) <= 2^("depth"(t) + 1) - 1$ for every term $t$, and show that for each
  $d$ there is a term of depth $d$ for which the bound is attained.
] <ch01-exer-size-depth>

#exercise("Unique readability for prefixes")[
  Suppose the signature has only constant symbols and unary function symbols, so terms
  are built from variables and constants by prefixing a single function symbol. Prove
  directly that no term is a proper initial segment of another term, without appealing
  to Auxiliary fact 1 of @ch01-thm-unique-readability.
] <ch01-exer-readability-prefix>

#exercise("Free generation fails for formulas")[
  Show that the clause $(x, A) |-> forall x, A$ is not injective on formulas taken
  modulo $equiv_alpha$: exhibit distinct pairs $(x, A)$ and $(y, B)$ with
  $forall x, A equiv_alpha forall y, B$. Conclude that the set of formulas *modulo*
  $equiv_alpha$, which is the set the rest of these notes call "the set of formulas", is
  not freely generated by the clauses of @ch01-def-formulas, and explain which part of
  @ch01-thm-recursion therefore needs a separate argument.
] <ch01-exer-alpha-not-free>

#exercise("Substitution with renaming")[
  In the language of arithmetic $(0, s, +, dot, <)$ together with one additional
  binary relation symbol $R$, compute $A[t\/x]$ for
  $A = forall y, exists z, (x < y and R(x, z))$ and $t = y + s(z)$. Check that no
  variable of $t$ is captured in the result, and identify the fresh variables chosen by
  @ch01-def-substitution together with the clause that required each of them.
] <ch01-exer-substitution>

#exercise("Defining well-foundedness")[
  (a) Write a second-order sentence, in the language of a single binary relation symbol
  $R$, that says that $R$ is well founded. (b) Explain why no set of first-order
  sentences defines the class of well-founded relations, quoting the metatheorem you
  use. (The compactness argument against finite axiomatizability, developed in @co8 and
  @ch01-exer-finiteness, is the model for the form of argument wanted in (b).)
] <ch01-exer-well-founded>

#exercise("Finiteness is second-order, not first-order")[
  Work in the *empty* language, so that a structure is a bare set and the only symbol
  available is equality.

  (a) Write a second-order sentence that is true in exactly the finite sets. Use a
  relation variable $F$ of arity $2$ for the graph of a function, express that $F$ is
  total, functional and injective, and use the fact that a set is finite if and only if
  every injective self-map of it is also surjective.

  (b) Show that no set $T$ of first-order sentences of the empty language is true in
  exactly the finite sets. Quote the metatheorem you use (MLC Corollaries 5.5.4 and
  5.5.5), and explain why every finite subset of the theory you build is satisfiable
  while the whole theory is not.

  (c) State which of the two arguments uses compactness, and say which of the two says
  something that a *second-order* theory could not reproduce.
] <ch01-exer-finiteness>

#exercise("Alpha equivalence and naive substitution")[
  Let $A = forall x, R(x, y)$ and $B = forall z, R(z, y)$, so that $A equiv_alpha B$.
  Compute the *naive* substitutions $A[z\/y]$ and $B[z\/y]$, obtained by replacing every
  free occurrence of $y$ by $z$ without renaming any bound variable, and show that the
  two results are not $equiv_alpha$. Which side condition of @ch01-def-substitution is
  doing the work here, and what does the example show about defining substitution
  directly on $equiv_alpha$-classes?
] <ch01-exer-alpha-subst>

#exercise("Evaluating propositional formulas")[
  Let $v$ assign $top$ to $P$, $bot$ to $Q$, and $top$ to $R$. Compute the truth values
  of $(P -> Q) -> R$, $P -> (Q -> R)$, $not (P and not P)$, and
  $(P or Q) -> (P and R)$. Which of these are valid?
] <ch02-exer-evaluate>

#exercise("Denotation and satisfaction")[
  Let $M = (NN, 0, s, +, dot, <)$ and let $sigma$ assign $2$ to $x$ and $3$ to $y$.
  Compute $(x + s(y)) dot x^(M, sigma)$ and decide whether
  $M models_sigma exists z, (x < z and z < y)$, justifying the quantifier clause you
  use.
] <ch02-exer-denotation>

#exercise("Only free variables matter")[
  (a) Complete the proof of @ch02-prop-free-vars for the case of the existential
  quantifier, writing the assignment updates out explicitly and checking both directions
  of the equivalence.
  (b) Show that the induction needs the hypothesis at *every* formula it visits: give
  $A$, $M$ and assignments $sigma, tau$ that agree on $op("fv")(B)$ for every *proper*
  subformula $B$ of $A$, yet $M models_sigma A$ and $M models_tau A$ differ.
] <ch02-exer-free-vars>

#exercise("Compactness in consequence form")[
  (a) Show that $T models phi$ iff no structure is a model of $T union {not phi}$, and
  that this is the same as $op("Mod")(T) subset.eq op("Mod")({phi})$.
  (b) Take as hypothesis the compactness theorem in the *satisfiability* form: if every
  finite subset of a set of sentences has a model, then the set has a model. Derive the
  *consequence* form stated after @ch02-prop-consequence-basics: if $T models phi$ then
  $T_0 models phi$ for some finite $T_0 subset.eq T$.
  (c) Deduce conversely the satisfiability form from the consequence form, so that the
  two are equivalent.
] <ch02-exer-unsat>

#exercise("A countermodel")[
  Show that $forall x, exists y, R(x, y)$ does not imply
  $exists y, forall x, R(x, y)$ by exhibiting a structure in which the first is true and
  the second false. Then show that the implication is valid when the universe has
  exactly one element.
] <ch02-exer-countermodel>

#exercise("Theories and their models")[
  Let $T$ be the theory in the language of a single binary relation symbol $<$ whose
  sentences say that $<$ is a strict linear order and that there are at least three
  elements. (a) Show that $T$ has models of every infinite cardinality. (b) Show that
  $T$ is not complete.
] <ch02-exer-theory>

#exercise("Instantiation and its converse")[
  Let $M$ be a structure, $sigma$ an assignment, $x$ a variable, $t$ a term and $A$ a
  formula. (a) Using @ch02-thm-substitution, show that if $M models_sigma forall x, A$
  then $M models_sigma A[t\/x]$.
  (b) Show that the converse fails, by exhibiting $M$, $sigma$, $A$ and $t$ with
  $M models_sigma A[t\/x]$ but $M models_sigma forall x, A$ false.
  (c) Explain why the corresponding statement for $exists$ --- from $M models_sigma
  exists x, A$ infer $M models_sigma A[t\/x]$ --- fails, and state the substitution
  statement that does follow from $exists$.
] <ch02-exer-instantiation>

#exercise("Maps of directed graphs")[
  Let $M$ have vertices 0 and 1 and the single directed edge $(0,1)$, and let $N$ have one vertex
  $a$ with a loop $(a,a)$. Determine whether the unique function from $|M|$ to $|N|$ is a graph
  homomorphism and whether it is an embedding. Justify both answers from the definitions.
] <co7-exer-graph-map>

#exercise("Terms under homomorphisms")[
  Prove by induction on terms that if $h:M -> N$ is a homomorphism and $sigma$ is an assignment in
  $M$, then
  $
    h(t^(M,sigma))=t^(N,h compose sigma).
  $
  Deduce that homomorphisms preserve atomic formulas under corresponding assignments whenever the
  atomic formula is an equality or a positive relation assertion.
] <co7-exer-term-preservation>

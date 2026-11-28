#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, proof, proof-sketch, reference-note, solution, lean-source, prerequisites, recall
#import "/notes/parts/03-logic-computability/lib.typ": reading-guide
#import "/notes/common/lean.typ": lean-snippet

= Computability and Decidability <ch05>

Completeness in Part I #part-ref(<co8>, [Chapter 8]) equates first-order validity with provability from finite derivations. Consequently, we can verify valid sentences mechanically by listing all formal proofs one after another: if a sentence is valid, that search eventually finds a proof and halts. Yet if the sentence is *not* valid, the proof search runs forever without ever stopping to report "no."

Does a smarter algorithm exist that always halts with a yes-or-no verdict for first-order validity, or for arbitrary decision problems about finite syntactic objects? Proving *impossibility* theorems of this kind requires replacing informal talk of mechanical recipes with a precise mathematical class of functions over which we can quantify and diagonalize.

#prerequisites[
  - *Formal Part I Core:* Natural-number induction and recursion from Part I #part-ref(<co5>, [Chapter 5]) (#part-ref(<co5-thm-induction>, [induction]), #part-ref(<co5-thm-recursion>, [recursion])); formal syntax and finite derivations, soundness, and completeness from Part I #part-ref(<co7>, [Chapter 7]) and #part-ref(<co8>, [Chapter 8]) (#part-ref(<ch04-def-provability>, [provability]), #part-ref(<ch04-thm-completeness-fo>, [completeness])).
  - *Formal Part III Core:* Theories, axiomatizability, and effective syntax coding from @ch06 (@ch06-def-theory).
  - *Informal intuition (for motivation only):* Familiarity with bounded `for`-loops versus unbounded `while`-loops, and with step-by-step mechanical execution on scratch memory, motivates the formal models below without entering Core proofs.
]

#reading-guide((
  ("The informal notion of an algorithm; effective syntax", [MLC #("\u{00A7}")8.1], [---], [---]),
  ("Primitive recursive functions, closure properties", [MLC #("\u{00A7}")8.1--8.2], [LAMR #("\u{00A7}")2.1], [TPIL #("\u{00A7}")8.3]),
  ("Pairing, coding of finite sequences and finite sets", [MLC #("\u{00A7}")8.3, #("\u{00A7}")10.2], [---], [TPIL #("\u{00A7}")7.4]),
  ("Further recursion schemas; recursion on well-founded relations", [MLC #("\u{00A7}")8.4--8.5], [LAMR #("\u{00A7}")2.2--2.3], [TPIL #("\u{00A7}")8.5]),
  ("Diagonalization: a computable function that is not primitive recursive", [MLC #("\u{00A7}")8.6], [---], [---]),
  ([Partial functions, the $mu$ operator, general recursive functions], [MLC #("\u{00A7}")11.1], [---], [---]),
  ([Universal functions, Kleene normal form, the $s$-$m$-$n$ theorem], [MLC #("\u{00A7}")11.1--11.2], [---], [---]),
  ("Undecidability of the halting problem; index sets", [MLC #("\u{00A7}")11.3--11.4], [---], [---]),
  ("Computably enumerable sets and semidecidability", [MLC #("\u{00A7}")11.4], [---], [---]),
  ("The recursion theorem", [MLC #("\u{00A7}")11.5], [---], [---]),
  ("Turing machines: definition and equivalence", [MLC #("\u{00A7}")11.6], [---], [---]),
  ("Many-one reducibility, completeness, Rice's theorem", [MLC #("\u{00A7}")11.3--11.4], [---], [---]),
))

The TPIL entries in the table point to Lean's treatment of recursion and
induction on $NN$ rather than to computability theory itself, matching the
primitive recursion schema of @ch05-def-primrec. The undecidability of
first-order validity and the decidability of Presburger arithmetic are treated
in @cmp-undecidability.

== Algorithms and Computable Functions

Proving that no algorithm solves a decision problem requires replacing the
informal notion of a mechanical procedure with a mathematical class of
functions over which one can quantify and diagonalize.

#definition("Algorithm, informally")[
  An _algorithm_ for a partial function $f : NN^k arrow.r NN$ is a finite list of
  instructions such that, given $n_1, dots, n_k$ in unary or binary notation, a
  device with unbounded scratch memory which follows the instructions
  mechanically produces $f(n_1, dots, n_k)$ after finitely many steps whenever
  that value is defined, and otherwise runs forever. "Mechanically" means that
  each step depends only on the current configuration and on finitely much
  locally visible information, and that no step requires knowing a value that is
  not written down.
] <ch05-def-algorithm>

@ch05-def-algorithm serves as an informal specification rather than a
mathematical object. Formal models realizing it are given below by
$mu$-recursive functions and Turing machines, and later by the lambda calculus.

#key-idea[Independently motivated formal models of computation define the exact
same class of partial functions $NN^k arrow.r NN$, so impossibility theorems
proved in one model transfer verbatim to every equivalent model.]

#definition("Computable function")[
  A partial function $f : NN^k arrow.r NN$ is _partial computable_ if some algorithm
  computes it. It is _computable_ if it is partial computable and total.
  A set $S subset.eq NN^k$ (equivalently, a $k$-ary relation on
  $NN$) is _computable_ (_decidable_) if its characteristic function
  $chi_S : NN^k arrow.r NN$ is computable, where
  $
    chi_S (vec(n)) = cases(
      1 & "if" vec(n) in S,
      0 & "if" vec(n) in.not S.
    )
  $
] <ch05-def-computable>

  Partial computability allows nontermination on some inputs. Characteristic
  functions of decidable sets are total, halting with $1$ or $0$ on every tuple.

#example("Total decision procedures versus partial searches")[
  The set of even natural numbers is decidable: dividing $n$ by $2$ and
  checking remainder $0$ always halts and returns $1$ or $0$. By contrast,
  consider the procedure that on input $n in NN$ tests $y = 0, 1, 2, dots$ in
  order and outputs $y$ as soon as $y^2 + y = n$. That procedure computes a
  partial function $f(n)$: it halts with $f(6) = 2$ and $f(12) = 3$, and runs
  forever on $n = 4$ (even though here a bounded check up to $n$ could stop it;
  for general searches over programs, no computable bound exists).
] <ch05-ex-total-partial>

The Church--Turing thesis---that every informally computable partial function
belongs to these formal classes---cannot be proved as a theorem because one side
is informal; what is proved is the extensional equivalence of the formal models.

== Primitive Recursion

#recall("Natural-number recursion")[
  #part-ref(<co5-thm-recursion>, [Part I Chapter 5's recursion theorem]) guarantees
  that specifying $f(0) = a$ and $f(n+1) = g(n, f(n))$ determines a unique
  total function $NN -> A$. Restricting $a$ and $g$ to be built inductively from
  basic arithmetic operations yields the primitive recursive functions.
]

Primitive recursion isolates computations whose iteration count is fixed in
advance by an input argument, so every function it generates is total.

#definition("Primitive recursive functions")[
  The _primitive recursive_ functions are the functions $NN^k arrow.r NN$ of all
  arities generated by the following clauses:
  + the constant zero function $z() = 0$;
  + the successor function $s(x) = x + 1$;
  + the projections $p^n_i (x_1, dots, x_n) = x_i$ for $1 <= i <= n$;
  + _composition_: if $g_1, dots, g_k : NN^n arrow.r NN$ and
    $h : NN^k arrow.r NN$ are primitive recursive, so is
    $vec(x) |-> h(g_1 (vec(x)), dots, g_k (vec(x)))$;
  + _primitive recursion_: if $g : NN^k arrow.r NN$ and
    $h : NN^(k+2) arrow.r NN$ are primitive recursive, so is the function $f$
    determined by
    $
      f(0, vec(x)) &= g(vec(x)), \
      f(n+1, vec(x)) &= h(n, f(n, vec(x)), vec(x)).
    $
] <ch05-def-primrec>

Every clause in @ch05-def-primrec plays an indispensable book-keeping role.
Projections allow a definition to ignore dummy arguments, reorder inputs, or
repeat a variable---for example, aligning a unary step function into the rigid
arity $(n+2)$ demanded by clause 5---while clause 5 itself restricts
$f(n+1, vec(x))$ to depend only on $n$, the single preceding value
$f(n, vec(x))$, and the parameters $vec(x)$. Course-of-values recursion and
bounded search are not instances of clause 5 directly, but they can be
simulated inside the class using the closure properties below and sequence
coding (MLC #("\u{00A7}")8.4).

#example("Addition and multiplication")[
  Addition satisfies $x + 0 = x$ and $x + (n+1) = s(x+n)$, so it is obtained by
  primitive recursion from the projection $p^1_1$ and from
  $h(n, y, x) = s(p^3_2 (n, y, x))$. Multiplication satisfies $x dot 0 = 0$ and
  $x dot (n+1) = x dot n + x$, so it is obtained from $z$ and from
  $h(n, y, x) = y + x$, using the primitive recursive addition just defined.
  Exponentiation follows the same pattern, placing basic arithmetic inside the
  primitive recursive class before @ch05-ex-diagonal shows that total computable
  functions strictly exceed it.
] <ch05-ex-arith>

#proposition("Closure properties")[
  The primitive recursive functions are closed under:
  + explicit definition: if $h$ is primitive recursive and
    $f(vec(x)) = h(g_1 (vec(x)), dots, g_k (vec(x)))$ where each $g_i$ is
    primitive recursive, then $f$ is primitive recursive;
  + adding and permuting dummy variables;
  + definition by cases: if $R_1, dots, R_k$ are primitive recursive relations
    that are pairwise disjoint and exhaustive and $f_1, dots, f_k$ are primitive
    recursive, then the function that takes the value $f_i (vec(x))$ on the
    region where $R_i$ holds is primitive recursive;
  + bounded sums and bounded products: if $f$ is primitive recursive then so are
    $
      (n, vec(x)) &|-> sum_(i < n) f(i, vec(x)) \
      (n, vec(x)) &|-> product_(i < n) f(i, vec(x)).
    $
] <ch05-prop-primrec-closure>

#proof[
  The first two claims are immediate from the projections: a projection can
  repeat or discard arguments, so the rigid arity of clause four of the
  definition costs no generality. For definition by cases, note that a
  primitive recursive relation $R$ has a primitive recursive characteristic
  function $chi_R$, by definition of a primitive recursive relation, and that
  the function $vec(x) |-> chi_(R_1)(vec(x)) dot f_1 (vec(x)) + dots +$
  $chi_(R_k)(vec(x)) dot f_k (vec(x))$ is obtained by composition and addition;
  disjointness and exhaustiveness make the sum reduce to the selected case. For
  bounded sums, the function
  $
    S(n, vec(x)) = sum_(i < n) f(i, vec(x))
  $
  satisfies
  $S(0, vec(x)) = 0$ and $S(n+1, vec(x)) = S(n, vec(x)) + f(n, vec(x))$, which is
  primitive recursion with $h$ obtained from $f$ and addition by composition;
  bounded products are the same argument with multiplication in place of
  addition.
]

Any bounded quantifier or bounded search over a primitive recursive predicate
remains primitive recursive because it unrolls into a finite recursion of length
given by the bound.

#definition("Bounded search")[
  Let $R subset.eq NN^(k+1)$ be a relation and let $b : NN^k arrow.r NN$ be a
  function. The _bounded search_ for $R$ below $b(vec(x))$ is the function
  $w : NN^k arrow.r NN$ defined by
  $
    w(vec(x)) = cases(
      min {i < b(vec(x)) | R(i, vec(x))}
        & "if" exists i < b(vec(x)), R(i, vec(x)),
      b(vec(x))
        & "if" forall i < b(vec(x)), not R(i, vec(x)).
    )
  $
] <ch05-def-bounded-search>

Returning the bound $b(vec(x))$ on failure keeps bounded search total and
primitive recursive; leaving the value undefined on failure would yield only a
bounded partial search. Dropping the bound $b(vec(x))$ altogether produces the
*unbounded* search operator $mu$ of the next section, where the absence of a
witness makes the result undefined and totality is lost.

#theorem("Bounded search is primitive recursive")[
  If $R subset.eq NN^(k+1)$ is a primitive recursive relation and
  $b : NN^k arrow.r NN$ is primitive recursive, then the bounded search $w$ for
  $R$ below $b$ is primitive recursive. Moreover, for all $vec(x) in NN^k$,
  $
    w(vec(x)) < b(vec(x)) &<=> exists i < b(vec(x)), R(i, vec(x)), \
    w(vec(x)) < b(vec(x)) &==>
      R(w(vec(x)), vec(x)) and forall j < w(vec(x)), not R(j, vec(x)).
  $
] <ch05-thm-bounded-search>

*Proof strategy.* To build $w(vec(x))$ via single-predecessor primitive
recursion, scan upward from $0$ to a variable counter $n$ using an auxiliary
function $v(n, vec(x))$ that latches onto the first witness $i < n$ it sees
and otherwise tracks $n$ itself. Inducting on $n$ verifies this invariant, and
evaluating at $n = b(vec(x))$ yields $w(vec(x))$.

#proof[
  Write $chi = chi_R$ and define $v(n, vec(x))$ by primitive recursion on the
  *counter* $n$, with the bound kept as a parameter:
  $ v(0, vec(x)) = 0, quad
    v(n+1, vec(x)) = cases(
      v(n, vec(x)) & "if" v(n, vec(x)) < n,
      n & "if" v(n, vec(x)) = n "and" chi(n, vec(x)) = 1,
      n+1 & "otherwise".) $
  Each clause uses only $v(n, vec(x))$, $n$ and primitive recursive data, and
  the case distinctions are between primitive recursive relations, so $v$ is
  primitive recursive by the previous proposition. Finally put
  $w(vec(x)) = v(b(vec(x)), vec(x))$, which is primitive recursive by
  composition.

  For correctness, prove by induction on $n$ the conjunction of two statements:
  either $v(n, vec(x)) < n$ and $v(n, vec(x))$ is the least $i < n$ with
  $R(i, vec(x))$, or $v(n, vec(x)) = n$ and there is no $i < n$ with
  $R(i, vec(x))$. For $n = 0$ the second alternative is vacuous. For the step,
  if the first alternative holds at $n$ it continues to hold at $n+1$, since a
  least witness below $n$ is also the least below $n+1$ and is smaller than
  $n+1$. Otherwise $v(n, vec(x)) = n$ and no witness lies below $n$; then the
  two remaining clauses inspect $n$ itself, producing $n$ exactly when $R(n, vec(x))$
  holds and $n+1$ otherwise. Substituting $n = b(vec(x))$ gives the claim.
]

Because the recursion runs for exactly $b(vec(x))$ steps with no unbounded
search, bounded search transfers to weak arithmetic theories; Chapter 3
exploits this finiteness to decide bounded formulas inside Robinson arithmetic.

#example("The factorial function is primitive recursive")[
  Define $0! = 1$ and $(n+1)! = n! dot (n+1)$. This is primitive recursion with
  $g() = 1$ and $h(n, y) = y dot s(n)$, and $h$ is primitive recursive because
  multiplication and successor are. Hence $n |-> n!$ is primitive recursive.
] <ch05-ex-factorial>

#example("A computable function that is not primitive recursive")[
  Enumerate the unary primitive recursive functions as $f_0, f_1, f_2, dots$ by
  coding their definitions as natural numbers (this is possible because a
  definition is a finite object built from finitely many clauses, and we may
  repeat functions to make the enumeration total). The function
  $g(x) = f_x (x) + 1$ is computable --- decode $x$, evaluate, add one --- but not
  primitive recursive: if $g = f_e$ then $g(e) = f_e (e)$ and also
  $g(e) = f_e (e) + 1$. The argument is a diagonal one, and it is the prototype
  of the halting problem argument below.
] <ch05-ex-diagonal>

@ch05-ex-diagonal separates computable from primitive recursive functions once
the universal evaluator $(x, y) |-> f_x (y)$ is itself computable; the same
diagonalization then proves that this evaluator is not primitive recursive
(MLC Theorem 8.6.1).

#theorem("Evaluation is not primitive recursive")[
  Let $"eval"(x, y)$ be the value of the unary primitive recursive function whose
  definition is coded by $x$, and $0$ if $x$ is not such a code. Then $"eval"$ is
  computable but not primitive recursive.
] <ch05-thm-eval>

#proof[
  Computability is clear from the description: decoding a finite definition and
  following its clauses is a mechanical procedure. Suppose, for contradiction,
  that $"eval"$ is primitive recursive. Then $x |-> "eval"(x, x) + 1$ is
  primitive recursive by composition and successor. Let $e$ code that function.
  Then $"eval"(e, e) = "eval"(e, e) + 1$, which is impossible.
]

The Lean snippet below defines the triangular numbers, proves their closed form
by induction (`two_mul_tri`), and proves membership in mathlib's `Nat.Primrec`
(`primrec_tri`) by instantiating the primitive recursion schema directly.

#lean-source("/lean/LogicAndComputation/Computability.lean", "ch05-primrec")
#lean-snippet("/lean/LogicAndComputation/Computability.lean", "ch05-primrec")

Here `Nat.Primrec.prec` encodes clause 5 of @ch05-def-primrec: `hleft` and
`hright` unpack the counter and previous value from the pair passed to the step
function, `hstep` computes `ih + (y + 1)`, `hpair0` provides the base pair, and
`hrec_eq` identifies the resulting `Nat.rec` term with the pattern-matching
definition `tri`. Note the contrast with ordinary Lean programming: pattern
matching via `tri` is convenient, whereas proving `Nat.Primrec` requires
packaging the step function explicitly through pair projections (`left`, `right`,
`pair`), mirroring @ch05-def-primrec.

== Partial Functions and Unbounded Search

By @ch05-thm-eval, no class of *total* functions closed under composition and
successor can contain its own universal evaluator: if every function in the
class were total, the diagonal function $"eval"(x, x) + 1$ would force a
contradiction. Admitting partial functions removes that diagonal
obstruction---a diagonalized value may diverge rather than return a conflicting
number---and models computations that fail to halt. Write $f(vec(x)) arrow.b$
when $f$ is defined at $vec(x)$ and $f(vec(x)) arrow.t$ when it is undefined.

#definition("Partial computable functions")[
  The _partial computable_ functions are the smallest class of partial functions
  $NN^k arrow.r NN$ containing the constant zero, the successor, and the
  projections, and closed under composition, primitive recursion, and the
  _unbounded search_ operator $mu y . g(y, vec(x))$, characterized by
  $
    (mu y . g(y, vec(x))) = y_0
      &<=> (forall j <= y_0, g(j, vec(x)) arrow.b) \
      &quad and g(y_0, vec(x)) = 0
      and forall j < y_0, g(j, vec(x)) != 0,
  $
  and undefined if no such $y_0 in NN$ exists. A function is _computable_ when
  it is partial computable and total.
] <ch05-def-partial-computable>

The delicate clause in the definition of $mu$ is that intermediate values must
all be defined: computing the least zero of $g$ evaluates $g(0), g(1), dots$ in
order, so divergence at any earlier index forces the search itself to diverge.
For instance, if $g(0, x) arrow.t$ and $g(1, x) = 0$, then $mu y . g(y, x)$ is
undefined even though $g(1, x) = 0$, because sequential search stalls at
$y = 0$ and never reaches $y = 1$. Under this requirement, unbounded search
corresponds to an upward `while` loop, whereas primitive recursion corresponds
to a `for` loop whose iteration bound is fixed in advance.

#example("Unbounded search as partial subtraction")[
  Let $"ne"(a, b)$ be $0$ if $a = b$ and $1$ otherwise (which is primitive
  recursive). Set $f(x, y) = mu z . "ne"(y + z, x)$. Because $y + z$ is total,
  every intermediate value is defined, and the search stops at the least $z$
  with $y + z = x$:
  - On $(5, 2)$, testing $z = 0, 1, 2, 3$ yields $"ne"(2, 5) = 1$,
    $"ne"(3, 5) = 1$, $"ne"(4, 5) = 1$, $"ne"(5, 5) = 0$, so $f(5, 2) = 3$.
  - On $(2, 5)$, $5 + z >= 5 > 2$ for every $z in NN$, so $"ne"(5 + z, 2) = 1$
    forever and $f(2, 5) arrow.t$.
  Thus unbounded search genuinely produces partial functions even when applied
  to total primitive recursive predicates.
] <ch05-ex-partial-subtraction>

Arbitrarily many nested `while`-loops can always be flattened into a *single*
unbounded search over a finite computation transcript, yielding an effective
indexing $phi_0, phi_1, phi_2, dots$ of all partial computable functions.

#theorem("Kleene normal form")[
  There are a primitive recursive predicate $T$ (coded as a primitive
  recursive function taking value $0$ when the predicate holds) and a
  primitive recursive function $U$ such that every partial computable function
  $f$ has an index $e in NN$ with
  $
    f(vec(x)) &= U (mu s . T(e, vec(x), s)), \
    f(vec(x)) arrow.b &<=> exists s in NN, T(e, vec(x), s) = 0,
  $
  and equality holds as partial functions: both sides converge on the exact
  same inputs $vec(x)$.
] <ch05-thm-normal-form>

#reference-note[MLC #("\u{00A7}")11.2, Theorem 11.2.4 constructs $T$ and $U$: the number
$s$ codes the entire finite computation history of program $e$ on input $vec(x)$,
and checking that $s$ is a valid halting transcript is primitive recursive.]

Given Kleene's indexing $phi_e$, one frequently wants to fix the first $m$
arguments of a program $e$ to constants $vec(a)$ and obtain the source code
index of the resulting $n$-ary program.

#example("Specializing a parameter by source transformation")[
  Suppose $e$ codes the two-argument addition program $(a, x) |-> a + x$.
  Fixing $a = 5$ does not wait for $e$ to run; instead, a simple syntactic
  rewriting of the instructions replaces the first input variable by the
  constant $5$, returning a new program index $e' = s^1_1 (e, 5)$ whose
  computed function is $phi_(e') (x) = 5 + x$. Notice that $s^1_1$ is *total*
  even when $phi_e$ itself might diverge on some inputs, because transforming
  program text always terminates.
] <ch05-ex-smn-concrete>

#theorem("s-m-n parameterization")[
  For each $m,n >= 0$, there is a total computable function $s^m_n$ such that,
  for every index $e$ of a partial computable function of arity $m+n$ and every
  parameter tuple $vec(a) in NN^m$, the following are equal as partial functions
  of $vec(x) in NN^n$:
  $
    phi_(s^m_n (e, vec(a))) = (vec(x) |-> phi_e (vec(a), vec(x))).
  $
  The index transformation is uniform in $(e, vec(a))$: it constructs a program
  that hard-codes $vec(a)$ and then simulates $e$.
] <ch05-thm-smn>

#reference-note[See MLC #("\u{00A7}")11.2, Theorem 11.2.5. The proof encodes the syntactic
operation of prepending instructions that load the constants $vec(a)$ before
executing program $e$; Section 2.8 applies this uniformity directly to build
many-one reductions between decision problems.]

#remark("Why the normal form matters")[
  @ch05-thm-normal-form collapses arbitrary nested uses of $mu$ into a single
  unbounded search over a primitive recursive predicate. Consequently,
  "$f(vec(x)) arrow.b$" is a $Sigma_1$ statement---an existential quantifier over
  a primitive recursive predicate---which is the syntactic form used to represent
  computations inside arithmetic in Chapter 3. Indexing all
  partial computable functions by $e$ also shows that the class is countable,
  whereas the set of all functions on $NN$ is uncountable.
]


== Turing Machines

Whereas @ch05-def-partial-computable builds partial computable functions
algebraically by closure operations, a Turing machine specifies computation step
by step via a finite-state controller acting on a linear tape.

#definition("Turing machine")[
  A _Turing machine_ is a triple $(n, m, delta)$ where $n >= 1$ is the number of
  states, $m >= 1$ is the number of symbols, state $0$ is the start state, symbol
  $0$ is the blank, and
  $ delta : {0, dots, n-1} times {0, dots, m-1} arrow.r {0, dots, m+1} times {0, dots, n-1} $
  is a partial function. If $delta(i, j) = (k, l)$ with $k < m$, the machine in
  state $i$ reading symbol $j$ writes $k$ and enters state $l$; if $k = m$ it
  moves left and enters state $l$; if $k = m+1$ it moves right and enters state
  $l$. A pair $(i, j)$ outside the domain of $delta$ is a halting situation.
] <ch05-def-turing-machine>

#definition("Configuration and computation")[
  A _configuration_ of $(n, m, delta)$ is a quadruple $(i, "left", j, "right")$
  where $i$ is a state, $j$ is the symbol under the head, and $"left", "right"$
  are finite sequences of symbols recording the non-blank contents of the tape
  to the left and to the right of the head. The _successor configuration_ is
  obtained by applying the instruction determined by $(i, j)$, moving the head
  and extending the recorded sequences as needed; trailing blanks are ignored. A
  _computation_ on input $u$ is a finite or infinite sequence of configurations
  beginning with the start configuration for $u$, in which each term is the
  successor of its predecessor. The machine _halts_ on $u$ if some computation
  on $u$ ends in a halting situation.
] <ch05-def-computation>

Encode a fixed-arity tuple as blocks of $1$s separated by a marker distinct
from both $1$ and blank. The block for $k$ contains exactly $k$ strokes, so empty
blocks represent zero without losing their positions. The head starts at the
leftmost cell of the encoding, or a blank for an empty encoding. For unary input
this is just a block of strokes. The output is the number of consecutive $1$s
immediately to the left of the head when the machine halts.

#example("Tracing a unary incrementer machine")[
  Take $n = 3$ states ($0, 1, 2$) and $m = 2$ symbols ($0$ for blank, $1$ for stroke).
  Define $delta(0, 1) = (3, 0)$ (move right in state $0$),
  $delta(0, 0) = (1, 1)$ (write a stroke and enter state $1$), and
  $delta(1, 1) = (3, 2)$ (move right and enter state $2$); all other pairs are undefined.
  On input $2$ the rule trace is
  $
    (0, epsilon, 1, 1) |-> (0, 1, 1, epsilon) |-> (0, 11, 0, epsilon)
      |-> (1, 11, 1, epsilon) |-> (2, 111, 0, epsilon).
  $
  The final blank has three consecutive strokes immediately to its left,
  so the output is $3$. More generally the machine scans a block of $k$ strokes
  (possibly empty), appends one stroke, and moves past it before halting.
] <ch05-ex-tm-trace>

Any effective input/output encoding yields the same class of partial
functions, because computable encoders and decoders compose with the machine.

#theorem("Turing machines and computable functions agree")[
  A partial function $NN^k arrow.r NN$ is computable in the sense of
  @ch05-def-partial-computable if and only if it is computed by some Turing
  machine.
] <ch05-thm-tm-equivalence>

#reference-note[See MLC #("\u{00A7}")11.6, Theorem 11.6.5. The proof is a simulation in each
direction: a Turing machine's computation is primitive recursive given the
machine and a step bound, so the computed function is partial computable; and the
recursion equations defining a partial computable function can be interpreted by
a machine that stores its arguments on the tape and maintains a stack of pending
subcomputations. MLC gives the strategy and omits the bookkeeping, noting that
nothing later depends on the details.]

#key-idea[Because Turing machines, $mu$-recursive functions, register machines,
and the lambda calculus define the same class of partial functions, computability
proofs can switch models according to need: machine constructions justify
concrete algorithms, whereas @ch05-thm-normal-form provides an arithmetic
normal form for metatheorems.]

== Decidable Sets

Decision problems are formalized as membership questions for subsets of $NN^k$
via their characteristic functions.

#definition("Decidable set and decision problem")[
  A set $S subset.eq NN^k$ is _decidable_ (also: computable, recursive) if
  $chi_S$ is computable, that is, if there is a total computable function
  $f : NN^k arrow.r {0, 1}$ deciding membership:
  $
    S "decidable" &<=> exists f : NN^k arrow.r {0, 1} "total computable", \
    &quad forall vec(n) in NN^k, (vec(n) in S <=> f(vec(n)) = 1),
  $
  so $f = chi_S$ (returning $1$ on members and $0$ otherwise). A
  _decision problem_ is a set presented in this form; the problem is decidable
  if the set is.
] <ch05-def-decidable>

Requiring the algorithm to halt on *every* input separates decidability from
semidecidability below. Closure under Boolean operations follows directly by
composing the decision procedures.

#proposition("Closure of decidable sets")[
  If $S, T subset.eq NN^k$ are decidable then so are $NN^k without S$,
  $S union T$, $S inter T$, and the symmetric difference of $S$ and $T$. If
  $f : NN^l arrow.r NN^k$ is computable and $S$ is decidable then $f^(-1) (S)$ is
  decidable. Every finite set and every set with finite complement is decidable.
] <ch05-prop-decidable-closure>

#proof[
  Given algorithms for $chi_S$ and $chi_T$, run them on the input and combine the
  answers: complement by swapping $0$ and $1$, union by taking the maximum,
  intersection by taking the minimum, symmetric difference by addition modulo
  two. For the preimage, compute $f(vec(n))$ first and then decide membership.
  A finite set is decided by comparing the input with each of its elements in
  turn; a cofinite set is decided by the same procedure applied to its
  complement.
]

#example("The set of primes is decidable")[
  On input $n$, check whether $2 <= n$ and then test every $d$ with
  $2 <= d < n$ for divisibility of $n$. Both the range of $d$ and the
  divisibility test are bounded and effective, so the procedure halts on every
  input and decides primality. In the notation of @ch05-thm-bounded-search, the
  set of primes is decided by a bounded search over the divisors below $n$. The
  procedure is inefficient but a decision procedure need not be efficient.
] <ch05-ex-primes>

The Lean snippet below formalizes this exact bounded-search architecture: `bsearch`
is defined by primitive recursion on its fuel parameter, `bsearchAux_sound` proves
that any returned index genuinely satisfies the predicate inside the window, and
`isPrimeB` instantiates the search to check concrete primes by evaluation (`by decide`).

#lean-source("/lean/LogicAndComputation/Computability.lean", "ch05-decidable")
#lean-snippet("/lean/LogicAndComputation/Computability.lean", "ch05-decidable")

Termination is built into the definition --- the recursion consumes fuel, so
`bsearch` always returns --- while `bsearchAux_sound` states that a positive
answer is correct. The converse, that a witness inside the window is found, is
`bsearchAux_complete`, which sits just outside the displayed region.

#remark("Decidable in principle")[
  Decidability is an absolute notion, not a complexity-theoretic one: a decision
  procedure may take more steps than the age of the universe. The theorems of
  this chapter address only the existence of algorithms, not feasible runtime;
  quantifier elimination for Presburger arithmetic in @cmp-undecidability
  proves decidability without being practically efficient.
]

== Computably Enumerable Sets

Some sets---such as the theorems of a computably axiomatized theory---can be
effectively listed one after another even when no algorithm decides
non-membership. We isolate this one-sided notion in two equivalent ways.

#definition("Computably enumerable set")[
  A set $S subset.eq NN$ is _computably enumerable_ (_c.e._, also: recursively
  enumerable, effectively enumerable) if $S$ is empty or $S$ is the range of a
  total computable function:
  $
    S "c.e." &<=> S = emptyset or exists f : NN arrow.r NN "total computable", \
    &quad S = {f(n) | n in NN}.
  $
  A relation $R subset.eq NN^k$ is c.e. if the corresponding set of codes of
  tuples is c.e.
] <ch05-def-ce>

Rather than listing all elements from scratch, one can also describe a procedure
that accepts members on demand while running forever on non-members:

#definition("Semidecidable set")[
  A set $S subset.eq NN$ is _semidecidable_ if there is a partial computable
  function $g : NN arrow.r NN$ that halts with output $1$ on members of $S$
  and diverges on non-members:
  $
    exists g : NN arrow.r NN "partial computable", forall n in NN, \
    (n in S <=> g(n) arrow.b) and (g(n) arrow.b ==> g(n) = 1).
  $
  A procedure computing such a $g$ is a _semidecision procedure_.
] <ch05-def-semidecidable>

#example("Proof enumeration as a semidecision procedure")[
  By completeness (Part I #part-ref(<co8>, [Chapter 8])), a first-order sentence
  $A$ is valid iff it has a finite derivation from no assumptions. Listing all
  finite derivation trees in stages and printing their conclusions enumerates
  the set of valid sentences; equivalently, running that enumeration until $A$
  appears gives a semidecision procedure for validity. What fails is stopping on
  *invalid* sentences: seeing $10^9$ derivations without $A$ never rules out a
  derivation at stage $10^9 + 1$.
] <ch05-ex-semidecidable>

Unlike decidability (which halts with $0$ on non-members), semidecidability
halts only on members and diverges outside $S$. @ch05-thm-ce-characterizations
shows that effective listing (@ch05-def-ce), semidecidability
(@ch05-def-semidecidable), primitive recursive listing, and existential
projection over decidable relations all define the exact same class of sets.

#theorem("Characterizations of c.e. sets")[
  For $S subset.eq NN$ the following are equivalent:
  + $S$ is empty or the range of a primitive recursive function;
  + $S$ is c.e., i.e. empty or the range of a computable function;
  + $S$ is the domain of a partial computable function;
  + $S$ is semidecidable;
  + $S = {n | exists m, R(n, m)}$ for some decidable relation $R$.
] <ch05-thm-ce-characterizations>

*Proof strategy.* Connect (1) -> (2) -> (3) -> (4) -> (5) -> (2) using
unbounded search to invert an enumeration into a domain, computation codes to
express halting as an existential over a decidable predicate, and diagonal
dovetailing over pairs $(n, m)$ to turn an existential projection into a listing.
Kleene's normal form (@ch05-thm-normal-form) closes the loop back to primitive
recursive ranges.

#proof[
  For $S = emptyset$, the partial function that diverges on every input has
  domain $S$, and the other characterizations hold as well. Otherwise (1)
  implies (2) trivially. For (2) implies (3), if $S$ is the range of a
  computable $f$, let $g(n)$ search for the least $m$ with $f(m)=n$,
  diverging if there is none.
  The search is an unbounded search for a decidable condition, so $g$ is partial
  computable, and its domain is exactly the range of $f$. For the third implies
  the fourth, run the algorithm for $g$ on input $n$ and print $1$ if and when it
  halts; the semidecision procedure halts exactly on the domain. For the fourth
  implies the fifth, a semidecision procedure halts on $n$ if and only if there
  is a number $m$ coding a halting computation of the procedure on $n$; the
  predicate "$m$ codes such a computation" is decidable, since it is a finite
  check of a finite object. For (5) implies (2) when $S$ is nonempty, choose
  $n_0 in S$. On input a code of $(n,m)$, test $R(n,m)$ and output $n$ on
  success and $n_0$ otherwise. Use $n_0$ for invalid pair codes too. This is
  a total computable function with range exactly $S$.

  To obtain (1) from (5) when $S$ is nonempty, fix $n_0 in S$. Because $R$ is
  decidable, its characteristic function $chi_R : NN^2 arrow.r {0, 1}$ is total
  computable; let $e$ be an index for $chi_R$ in @ch05-thm-normal-form. By
  that normal form, $R(n, m)$ holds if and only if there is a halting
  computation transcript $t$ of program $e$ on $(n, m)$ returning $1$. Using a
  primitive recursive pairing function $chevron.l m, t chevron.r$ with primitive
  recursive projections $pi_1, pi_2$, define the new relation $R'(n, p)$ to hold
  precisely when
  $
    &T(e, n, pi_1 (p), pi_2 (p)) = 0 and U(pi_2 (p)) = 1 \
    &quad and forall j < pi_2 (p), T(e, n, pi_1 (p), j) != 0.
  $
  Because $T$, $U$, the projections $pi_1, pi_2$, and bounded universal
  quantification (@ch05-thm-bounded-search) are all primitive recursive, $R'$ is
  a primitive recursive relation, and the existential projection is preserved:
  $n in S <=> exists m, R(n, m) <=> exists p, R'(n, p)$, where $pi_2 (p)$ acts
  as a finite computation certificate for $R(n, pi_1 (p))$. Now define a
  primitive recursive function $h(k)$ that unpacks $k$ into $(n, p)$ and
  outputs $n$ if $R'(n, p)$ holds and $n_0$ otherwise. Because $R'$ and the
  unpairing maps are primitive recursive, $h$ is primitive recursive, and its
  range is $S$.
]

One can also enumerate a projection by scanning all pairs $(n,m)$ in order of
increasing $n+m$ and outputting each accepted $n$. An unbounded inner loop
over $m$ for a fixed $n$ would never reach the next $n$.

#proposition("Closure of c.e. sets")[
  If $S$ and $T$ are c.e. then $S union T$ and $S inter T$ are c.e. If
  $f : NN arrow.r NN$ is computable and $S$ is c.e. then $f^(-1)(S)$ is c.e.
] <ch05-prop-ce-closure>

#proof[
  For the union, dovetail semidecision procedures for $S$ and $T$ and halt as
  soon as either halts; for the intersection, run both procedures on the input in
  parallel and halt when both have halted. For the preimage, compute $f(n)$ and
  then semidecide membership of the value in $S$. Equivalently, if
  $S = "range"(g)$, then $f^(-1)(S)$ is the domain of the partial computable
  function that searches for a preimage of $f(n)$ under $g$.
]

Notice what is missing from @ch05-prop-ce-closure: c.e. sets are *not* closed
under complements. Indeed, having semidecision procedures for both a set and
its complement eliminates divergence altogether:

#corollary("Decidable if and only if c.e. and co-c.e.")[
  A set $S$ is decidable if and only if both $S$ and its complement are c.e.
] <ch05-cor-decidable-iff>

#proof[
  If $S$ is decidable then both $S$ and its complement are decidable, hence c.e.
  Conversely, dovetail the semidecision procedures for $S$ and its complement
  on the input $n$. Since $n$ lies in exactly one of the sets, exactly one of
  the procedures halts; answer $1$ if it is the procedure for $S$ and $0$
  otherwise. This also works when one of the sets is empty.
]

Using Kleene's normal form, we can now exhibit the central c.e. set of
computability theory: the set of halting program--input pairs.

#theorem("The halting set is c.e.")[
  Let $H = {(e, vec(x)) | phi_e (vec(x)) arrow.b}$ be the halting set, where
  $phi_e$ is the $e$-th partial computable function. Then $H$ is c.e., and so is
  the diagonal halting set $K = {e | phi_e (e) arrow.b}$.
] <ch05-thm-halting-ce>

#proof[
  By @ch05-thm-normal-form, $phi_e (vec(x)) arrow.b$ holds if and only if there
  is $s$ with $T(e, vec(x), s)$, where $T$ is primitive recursive, hence
  decidable. Thus $H$ has the form ${(e, vec(x)) | exists s, R(e, vec(x), s)}$
  with $R$ decidable, and is c.e. by @ch05-thm-ce-characterizations. The same
  argument applies to $K$, which is the special case $vec(x) = (e)$.
]

== The Halting Problem

The halting set $H$ separates computably enumerable sets from decidable sets:
it is c.e. by @ch05-thm-halting-ce, yet diagonalization rules out any decision
procedure for it. Consequently, by @ch05-cor-decidable-iff, the complement of
$H$ is not even c.e.

#theorem("Undecidability of the halting problem")[
  Both the halting set $H = {(e, x) | phi_e (x) arrow.b}$ and the diagonal
  halting set $K = {e | phi_e (e) arrow.b}$ are undecidable.
] <ch05-thm-halting-undecidable>

*Proof strategy.* Assume for contradiction that a total computable function
$chi_H$ decides halting, and build a diagonal partial computable function $g$
that intentionally diverges whenever $phi_x (x)$ halts and halts whenever
$phi_x (x)$ diverges. Evaluating $g$ at its own program index $e$ forces $g(e)$
to halt if and only if it diverges.

#proof[
  Suppose, for contradiction, that $chi_H$ is computable. Define the partial
  function
  $
    g(x) = cases(0 & "if" chi_H (x, x) = 0, "undefined" & "otherwise".)
  $
  The definition is effective: on input $x$, compute $chi_H (x, x)$ and, if the
  answer is $0$, output $0$ (otherwise enter an infinite search such as
  $mu y . 1$). Hence $g$ is partial computable, so $g = phi_e$ for
  some index $e$. Now compute:
  $ g(e) arrow.b
      <=> chi_H (e, e) = 0
      <=> phi_e (e) arrow.t
      <=> g(e) arrow.t. $
  The first equivalence is the definition of $g$, the second is the definition of
  $H$, and the third is $g = phi_e$. The two ends are contradictory, so $chi_H$
  is not computable.

  For $K$ the same diagonal argument applies, with $chi_K$ in place of $chi_H$. Suppose
  $chi_K$ is computable and define the partial function
  $
    h(x) = cases(0 & "if" chi_K (x) = 0, "undefined" & "otherwise".)
  $
  As above $h$ is partial computable, so $h = phi_e$ for some index $e$, and
  $
    phi_e (e) arrow.b <=> chi_K (e) = 0 \
    &<=> e in.not K \
    &<=> phi_e (e) arrow.t,
  $
  where the first equivalence uses $h = phi_e$, the second says that $chi_K$ is the
  characteristic function of $K$, and the third is the definition of $K$. The two ends are
  contradictory, so $chi_K$ is not computable either. Undecidability of $K$ can also be
  obtained by reduction, but only in the direction that the properties of reductions
  support: $H$ reduces to $K$ (as the proof of @ch05-thm-halting-complete below makes
  explicit), and @ch05-prop-reduction then transfers undecidability from $H$ to $K$. The
  reduction $K <=_m H$ given by $e |-> (e, e)$ exists as well, but it says nothing about
  $K$, since a reduction only transfers undecidability from its source to its target.
]

#corollary("No universal computable relation")[
  There is no decidable binary relation $R subset.eq NN^2$ that indexes all
  decidable subsets of $NN$:
  $
    not exists R subset.eq NN^2 "decidable", forall S subset.eq NN "decidable", \
    exists e in NN, forall n in NN, (n in S <=> R(e, n)).
  $
] <ch05-cor-no-universal>

#proof[
  Given a decidable $R$, the set $S = {n | not R(n, n)}$ is decidable. If $e$
  indexed it, then $e in S <=> not R(e, e) <=> not (e in S)$, a contradiction.
]

A decision procedure for $H$ would yield a universal decidable relation
indexing all c.e. (and hence all decidable) sets, contradicting
@ch05-cor-no-universal. Later chapters use this relational form to convert
undecidability into undefinability and incompleteness via representability.

#remark("The recursion theorem")[
  A related but distinct diagonal result states that every computable total
  function $f$ has a fixed point in the sense that there is an index $e$ with
  $phi_e = phi_(f(e))$: a program can be constructed which, in effect, knows its
  own index. See MLC #("\u{00A7}")11.5 for the statement and proof. The recursion theorem is
  the computability-theoretic ancestor of the diagonal lemma of Chapter 3.
]

== Computable Reductions

To prove that a new problem is undecidable it is enough to translate a known
undecidable problem into it, by a total computable translation that preserves
membership answers.

#definition("Many-one reducibility")[
  Let $A, B subset.eq NN$. Then $A$ is _many-one reducible_ to $B$, written
  $A <=_m B$, if there is a total computable function $f : NN arrow.r NN$
  (called a _many-one reduction_ of $A$ to $B$) preserving membership:
  $
    A <=_m B &<=> exists f : NN arrow.r NN "total computable", \
    &quad forall n in NN, (n in A <=> f(n) in B).
  $
] <ch05-def-many-one>

Notice the direction of the notation $A <=_m B$: it means "$A$ is at most as
hard as $B$." A common pitfall is reversing this direction. Because the
reducing map $f$ need not be surjective, $A$ can be trivially decidable while
$B$ is undecidable.

#example("A simple reduction and the direction trap")[
  Let $E = {2 k | k in NN}$ be the even numbers and $O = {2 k + 1 | k in NN}$
  be the odd numbers. The computable function $f(n) = n + 1$ satisfies
  $n in E <=> f(n) in O$, witnessing $E <=_m O$.

  Now fix an index $c$ of the everywhere undefined function, so $c in.not K$,
  and consider the constant map $g(n) = c$. Then $n in emptyset <=> g(n) in K$
  holds for every $n$ (both sides are false), witnessing $emptyset <=_m K$.
  Thus $A <=_m B$ with $B$ undecidable never implies $A$ is undecidable; rather,
  $A$ undecidable implies $B$ undecidable.
] <ch05-ex-reduction-direction>

#proposition("Properties of many-one reducibility")[
  For all $A, B, C subset.eq NN$:
  + $A <=_m A$;
  + if $A <=_m B$ and $B <=_m C$ then $A <=_m C$;
  + if $A <=_m B$ and $B$ is decidable then $A$ is decidable;
  + if $A <=_m B$ and $A$ is undecidable then $B$ is undecidable;
  + if $A <=_m B$ and $B$ is c.e. then $A$ is c.e.
] <ch05-prop-reduction>

#proof[
  The identity reduces $A$ to itself. If $f$ reduces $A$ to $B$ and $g$ reduces
  $B$ to $C$, then $g compose f$ is computable and $n in A <=> f(n) in B <=>
  g(f(n)) in C$. For the third claim, $chi_A (n) = chi_B (f(n))$, which is
  computable by composing. The fourth is the contrapositive of the third, and the
  fifth follows from @ch05-prop-ce-closure applied to the preimage under $f$.
]

#example("Reducing the halting problem to a fixed-input problem")[
  Let $S = {e | phi_e (0) arrow.b}$, the set of programs that halt on input $0$.
  Fixing the input to $0$ does not make halting decidable, because any input $x$
  can be hard-coded into the program index: given $(e, x)$, construct the index
  $e'$ of the program that ignores its input and simulates $phi_e$ on $x$. Then
  $phi_(e') (0) arrow.b$ if and only if $phi_e (x) arrow.b$, so $(e, x) |-> e'$
  is a reduction of $H$ to $S$. The construction of $e'$ from $(e, x)$ is
  effective; formally this is an instance of the $s$-$m$-$n$ theorem
  (@ch05-thm-smn; MLC #("\u{00A7}")11.2, Theorem 11.2.5), obtained by applying $s^2_1$ to
  the universal index for $(e, x, y) |-> phi_e (x)$.
] <ch05-ex-reduction-zero>

#definition("Complete c.e. set")[
  Let $C$ be a class of subsets of $NN$ (for example, the c.e. sets). A set
  $A subset.eq NN$ is _$C$-hard_ (under many-one reducibility) if every
  $B in C$ reduces to $A$, and _$C$-complete_ if in addition $A in C$:
  $
    A "is" C"-hard" &<=> forall B in C, B <=_m A, \
    A "is" C"-complete" &<=> A in C and forall B in C, B <=_m A.
  $
  In particular, $A$ is _c.e.-complete_ when $A$ is c.e. and $B <=_m A$ for
  every c.e. set $B$.
] <ch05-def-complete>

Every c.e.-complete set sits at the maximum many-one degree of the c.e.
hierarchy: deciding any single c.e.-complete set would immediately decide all
c.e. sets.

#theorem("The halting problem is complete")[
  $H$ is complete for the c.e. sets; so are $K$ and
  $S = {e | phi_e (0) arrow.b}$.
] <ch05-thm-halting-complete>

*Proof strategy.* To reduce an arbitrary c.e. set $A$ to $H$, express $A$ as
the domain of some $phi_e$ via @ch05-thm-ce-characterizations and map
$n |-> (e, n)$. Completeness of $S$ and $K$ then follows by transitivity of
$<=_m$ using the parameter-baking trick of @ch05-ex-reduction-zero.

#proof[
  $H$ is c.e. by @ch05-thm-halting-ce. Let $A$ be c.e. By
  @ch05-thm-ce-characterizations, $A$ is the domain of $phi_e$ for some $e$, so
  $n in A <=> phi_e (n) arrow.b <=> (e, n) in H$. The map $n |-> (e, n)$ is
  computable, so it is a many-one reduction of $A$ to $H$. Hence $H$ is
  complete.

  For $S = {e | phi_e (0) arrow.b}$: $S$ is c.e., since $e in S$ holds if and only if
  there is $s$ with $T(e, 0, s)$, where $T$ is the primitive recursive, hence decidable,
  predicate of @ch05-thm-normal-form; so $S$ has the form ${e | exists s, R(e, s)}$ with
  $R$ decidable, and @ch05-thm-ce-characterizations applies. The example
  @ch05-ex-reduction-zero shows $H <=_m S$, and composing a reduction $A <=_m H$ with it
  gives a reduction $A <=_m S$ by the composition clause of @ch05-prop-reduction, for
  every c.e. $A$. Hence $S$ is complete.

  For $K$: $K$ is c.e. by @ch05-thm-halting-ce. The halting set reduces to $K$: given
  $(e, x)$, let $d(e, x)$ be an index of the program that ignores its input and simulates
  $phi_e$ on $x$, which is computable in $(e, x)$ by the same $s$-$m$-$n$ instance as in
  @ch05-ex-reduction-zero. That program halts on every input exactly when the simulated
  computation halts, so $phi_(d(e,x)) (d(e,x)) arrow.b$ if and only if
  $phi_e (x) arrow.b$, and $(e, x) |-> d(e, x)$ witnesses $H <=_m K$. Composing a
  reduction $A <=_m H$ with this one gives $A <=_m K$ by @ch05-prop-reduction, for every
  c.e. $A$. Hence $K$ is complete.
]

#remark("Rice's theorem")[
  @ch05-ex-reduction-zero generalizes to every extensional property of partial
  computable functions: no nontrivial property of the
  *function* computed by a program is decidable. Precisely, if $C$ is a set of
  partial computable functions which is neither empty nor all of them, then
  ${e | phi_e in C}$ is undecidable. See MLC #("\u{00A7}")11.3, Theorem 11.3.6. The theorem
  is a reduction result: every nontrivial index set computes the halting problem.
  Quantitative resource-bounded computation---finite automata, Boolean circuits, $"P"$ vs. $"NP"$, $"PSPACE"$, randomness, interactive proofs, cryptography, and quantum computation---is developed systematically in Part XVI (Theoretical Computer Science).
]

Returning to our opening question, we now have the exact mathematical machinery
needed to separate semidecidability from decidability. Primitive recursion with
unbounded search ($mu$-recursion) and Turing machines define the exact same class
of partial computable functions (@ch05-thm-tm-equivalence); Kleene's normal
form (@ch05-thm-normal-form) reduces halting to a single existential witness
over a primitive recursive predicate; diagonalization produces the c.e. yet
undecidable halting sets $H$ and $K$ (@ch05-thm-halting-undecidable); and
many-one reducibility transfers undecidability from $H$ to new targets.

#key-idea[Chapters 3 and 4 combine Kleene's normal form (@ch05-thm-normal-form)
with Robinson arithmetic Q (@ch06-def-q) to represent computable relations
inside arithmetic---turning the undecidability of $H$ into both G#("\u{00F6}")del's
incompleteness theorems (@ch06-inc) and the undecidability of first-order
validity (@cmp-undecidability).]

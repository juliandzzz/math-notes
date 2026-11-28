#import "/notes/common/template.typ": (
  corollary, definition, example, exercise, key-idea, lemma, prerequisites,
  proof, proof-sketch, proposition, recall, reference-note, remark, theorem,
)
#import "/notes/common/references.typ": part-ref
#import "/notes/common/tables.typ": data-table, guide-table

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.1fr, 1.95fr, 1.25fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

= Boolean Circuits and Non-Uniform Computation <tcs-u2-chapter>

A Turing machine is a *uniform* algorithm: one fixed finite program handles inputs of every length $n in NN$. Suppose instead that we fix the input length $n$ in advance and ask how many elementary logic gates---such as $"AND"$, $"OR"$, $"NOT"$, or $"NAND"$---are needed to compute a Boolean function $f : {0, 1}^n -> {0, 1}$. This *non-uniform* model of computation directly models digital hardware, reveals a dramatic counting gap between easy and generic functions, and provides the cleanest bridge from Turing machines to the Cook--Levin theorem in Chapter 3.

#prerequisites[
  - *Formal Core prerequisites:* Propositional logic (Part I, Chapter 1), Turing machines (#part-ref(<ch05>, [Part III, Chapter 2])), and finite counting / Stirling estimates (#part-ref(<dm-c-chapter>, [Part XII, Chapters 1 and 3])).
  - *Forward interface:* The Karp--Lipton theorem (@tcs-u2-thm-karp-lipton) refers to the Polynomial Hierarchy classes $Sigma_2^p, Pi_2^p$, developed systematically in Chapter 4.
]

#reading-guide((
  ([Boolean circuits, universality, NAND basis], [Barak [1, Chs. 3--4]; Arora--Barak [4, #("\u{00A7}")6.1]], [Proved in full]),
  ([Shannon's $Omega(2^n / n)$ lower bound], [Barak [1, Ch. 5]; Arora--Barak [4, Theorem 6.21]], [Proved in full]),
  ([Circuit simulation of TMs and $"P" subset.eq "P/poly"$], [Arora--Barak [4, #("\u{00A7}")#("\u{00A7}")6.1--6.2]; Sipser [2, #("\u{00A7}")9.3]], [Proved in full]),
  ([Karp--Lipton theorem and parallel classes $"NC", "AC"^0$], [Arora--Barak [4, #("\u{00A7}")#("\u{00A7}")6.4--6.7]], [Karp--Lipton proved in full; depth classes introduced]),
))

== Boolean Circuits and Universality <tcs-u2-sec-circuits>

#definition("Boolean circuit")[
  A *Boolean circuit* $C$ with $n$ inputs and $m$ outputs over the standard basis ${"AND"_2, "OR"_2, "NOT"}$ (or equivalently the single-gate basis ${"NAND"_2}$) is a finite directed acyclic network of wires. Its source vertices are labeled by input variables $x_1, dots, x_n$ or constants $0, 1$. Each internal vertex (*gate*) is labeled by a basis operation, and its incoming wires fill that operation's input slots; two slots may receive wires from the same predecessor. There are $m$ designated output positions, each naming a vertex.
  + The *size* $|C|$ of $C$ is its number of gates, not counting input or constant vertices.
  + The *depth* $"depth"(C)$ is the maximum number of gates on a directed path from a source to an output.
  + Evaluating gates in topological order computes a function $f_C : {0, 1}^n -> {0, 1}^m$.
] <tcs-u2-def-circuit>

Because $"NOT"(a) = "NAND"(a, a)$, $"AND"(a, b) = "NOT"("NAND"(a, b))$, and $"OR"(a, b) = "NAND"("NOT"(a), "NOT"(b))$, changing between the De Morgan basis ${"AND"_2, "OR"_2, "NOT"}$ and ${"NAND"_2}$ alters circuit size and depth by at most a constant factor of $3$.

#proposition("Universality of Boolean circuits")[
  Every Boolean function $f : {0, 1}^n -> {0, 1}$ ($n >= 1$) is computed by a Boolean circuit over ${"AND"_2, "OR"_2, "NOT"}$ of size at most $O(n 2^n)$ (indeed, at most $O(2^n / n)$ by Lupanov's theorem).
] <tcs-u2-prop-universality>

#proof[
  Write $f$ in disjunctive normal form (DNF):
  $
    f(x_1, dots, x_n) = or.big_(a in f^(-1)(1)) and.big_(i=1)^n ell_(a, i)(x_i),
  $
  where $ell_(a, i)(x_i) = x_i$ if $a_i = 1$ and $not x_i$ if $a_i = 0$. Computing all $n$ negations takes $n$ gates; each minterm $a in f^(-1)(1)$ takes $n - 1$ binary $"AND"$ gates; and combining $|f^(-1)(1)| <= 2^n$ minterms takes at most $2^n - 1$ binary $"OR"$ gates. If there are no minterms, output the constant $0$. The total gate count is at most $n + n 2^n = O(n 2^n)$. (Partitioning the truth table into blocks and reusing shared subfunctions tightens this to $(1 + o(1)) 2^n / n$; see Jukna [14, Theorem 1.13].)
]

== Shannon's Counting Lower Bound <tcs-u2-sec-shannon>

Although we still cannot prove super-linear circuit lower bounds for any explicit language in $"NP"$, Claude Shannon showed in 1949 that *almost every* Boolean function requires exponentially large circuits.

#theorem("Shannon's counting theorem")[
  For every sufficiently large $n$, at least a $1 - 2^(-2^(n - 1))$ fraction of all Boolean functions $f : {0, 1}^n -> {0, 1}$ require Boolean circuit size strictly greater than $2^n / (10 n)$ over ${"NAND"_2}$.
] <tcs-u2-thm-shannon>

#proof[
  Let $N(n, s)$ be the number of functions on $n$ bits computed by $"NAND"_2$ circuits with at most $s$ gates. Merge like-labeled sources so that the circuit uses only the $n$ input vertices and the two constant vertices. Pad with unused gates to exactly $s$, number the gates in topological order, and record each gate's ordered pair of predecessors and the designated output vertex. Each index has at most $n + s + 2$ possibilities, so
  $
    N(n, s) <= (n + s + 2)^(2 s + 1).
  $
  Now set $s := floor(2^n / (10 n))$. For all sufficiently large $n$, $s >= 1$ and $n + s + 2 <= 2^n$, so
  $
    log_2 N(n, s) <= (2 s + 1) n <= 3 s n <= frac(3 dot.c 2^n, 10) <= 2^(n - 1).
  $
  There are $2^(2^n)$ Boolean functions on $n$ bits in total. Thus at most a $2^(-2^(n - 1))$ fraction can be computed with at most $s$ gates.
]

#remark("Non-uniformity versus computability")[
  Because a *circuit family* $(C_n)_(n >= 0)$ is allowed to choose a different circuit $C_n$ for each input length $n$ with no algorithmic rule generating $C_n$ from $1^n$, even *undecidable* languages can have tiny circuits! Specifically, let $U subset.eq {1}^*$ be the unary encoding of the Halting Problem $H$ (#part-ref(<ch05>, [Part III, Chapter 2])): $1^n in U <=> n in H$. For each $n >= 1$, $U inter {0, 1}^n$ is either ${1^n}$ (computable by an $"AND"$ tree with $n - 1$ gates and depth $O(log n)$) or $emptyset$ (the constant $0$). The length-zero circuit is a constant. Thus $U$ has linear-size, logarithmic-depth circuits yet is undecidable.
] <tcs-u2-rem-unary-undecidable>

== Circuit Families, Advice, and P/poly <tcs-u2-sec-ppoly>

#definition("Circuit complexity class SIZE and P/poly")[
  A *circuit family* $cal(C) = (C_n)_(n >= 0)$ decides a language $L subset.eq {0, 1}^*$ if $C_n(x) = L(x)$ for every $n >= 0$ and $x in {0, 1}^n$. In particular, $C_0$ can simply output the bit indicating whether $epsilon in L$. For $T : NN -> NN$, let $"SIZE"(T(n))$ be the class of languages decided by circuit families with $|C_n| <= T(n)$. Define
  $
    "P/poly" := union.big_(c >= 1) "SIZE"((n + 1)^c).
  $
] <tcs-u2-def-ppoly>

Equivalently, $"P/poly"$ is the class of languages decided by a polynomial-time Turing machine $M(x, a_(|x|))$ that receives a polynomially bounded *advice string* $a_n$ depending only on the input length $n = |x|$, including $a_0$ for the empty input.

#theorem("Polynomial-time Turing machines have polynomial circuits (P subset.eq P/poly)")[
  If a Turing machine $M$ decides $L subset.eq {0, 1}^*$ in time $T(n) >= max(1, n)$, then $L in "SIZE"(O(T(n)^2))$. Oblivious simulation sharpens this to $O(T(n) log(max(2, T(n))))$ gates (see Arora--Barak [4, Chapter 6]). In particular, $"P" subset.eq "P/poly"$.
] <tcs-u2-thm-p-in-ppoly>

#proof[
  Fix input length $n$ and let $t := T(n)$. Give accepting and rejecting halts self-loops so that all runs can be read after exactly $t$ steps. Each tape needs a window of only $O(t)$ cells, covering the input and all positions reachable in $t$ moves. A *computation tableau* encodes the configurations at steps $0, dots, t$, using a constant number of bits per cell for its symbol and a head marker, plus the finite control state at each step. The initial row is wired from the input bits and fixed constants.

  To construct the next row, collect the currently scanned symbol of each tape by masking every cell's symbol with its head marker and taking a binary $"OR"$ over the masked bits. This costs $O(t)$ gates since $M$ has a fixed number of tapes and a finite alphabet. The state and scanned symbols determine the transition via a constant-size circuit by @tcs-u2-prop-universality. Fan out its state, write, and move signals: each cell updates its symbol from its own marker and receives its new marker from itself or a neighbor according to the move signal. Thus the rest of the row also takes $O(t)$ gates.

  Wiring $t$ such updates and testing whether the final state is accepting yields a circuit $C_n$ of size $O(t^2) = O(T(n)^2)$ computing $M(x)$ for all $x in {0, 1}^n$.
]

When $M$ runs in polynomial time, choose an explicit integer polynomial clock $t(n) >= max(1, n)$ bounding its running time. A generator on $1^n$ enumerates the rows, cells, and gates above using polynomially bounded counters, producing the standard binary circuit description in polynomial time. Conversely, a polynomial-time generator and a sequential circuit evaluator together give a polynomial-time decider. Thus polynomial-time uniform polynomial-size circuit families capture $"P"$.

Can $"NP"$ have polynomial-size circuits? Because $"P/poly"$ contains undecidable languages (@tcs-u2-rem-unary-undecidable), $"NP" subset.eq "P/poly"$ does not immediately imply $"P" = "NP"$. Nevertheless, Richard Karp and Richard Lipton proved that it would collapse the entire Polynomial Hierarchy (formally defined in Chapter 4, @tcs-u4-def-ph).

#theorem("Karp\u{2013}Lipton theorem")[
  If $"NP" subset.eq "P/poly"$, then $"PH" = Sigma_2^p = Pi_2^p$.
] <tcs-u2-thm-karp-lipton>

#proof[
  By Chapter 4's collapse criterion (@tcs-u4-prop-ph-collapse), it suffices to show $Pi_2^p subset.eq Sigma_2^p$. Let $L in Pi_2^p$, so there exists a polynomial-time predicate $V$ and polynomial $p$ with
  $
    x in L <=> forall y in {0, 1}^(p(|x|)) exists z in {0, 1}^(p(|x|)), V(x, y, z) = 1.
  $
  The inner condition $exists z, V(x, y, z) = 1$ defines an $"NP"$ language, hence reduces via Cook--Levin (@tcs-u3-thm-cook-levin) to $"SAT"$ on formulas of length $m = "poly"(|x|)$. Assuming $"NP" subset.eq "P/poly"$, there exists a polynomial-size circuit family deciding $"SAT"$, and by self-reducibility of $"SAT"$ (@tcs-u3-prop-search-decision) there exists a polynomial-size *witness-finding* circuit $W_m$ that, given any satisfiable formula $phi$ of size $m$, outputs a satisfying assignment $W_m(phi)$ (fixing variables one by one and querying the decision circuit).

  Consequently, we can test $x in L$ using a $Sigma_2^p$ formula: *existentially* guess the polynomial-size circuit $W$ (valid for all $m <= "poly"(|x|)$), and *universally* verify that for every $y in {0, 1}^(p(|x|))$, translating $(x, y)$ into its $"SAT"$ instance $phi_(x, y)$ and evaluating $a = W(phi_(x, y))$ produces a valid satisfying assignment $phi_(x, y)(a) = 1$:
  $
    x in L <=> exists W "of size" <= q(|x|) forall y in {0, 1}^(p(|x|)), phi_(x, y)(W(phi_(x, y))) = 1.
  $
  If $x in L$, the true witness-finding circuit $W_m$ satisfies the universal check for every $y$. Conversely, if *any* circuit $W$ passes the universal check, then every $y$ yields a concrete satisfying assignment $W(phi_(x, y))$ certifying $exists z, V(x, y, z) = 1$, so $x in L$. Thus $L in Sigma_2^p$.
]

== Circuit Depth and Parallel Complexity <tcs-u2-sec-parallel>

Circuit *size* corresponds to sequential work; circuit *depth* corresponds to parallel time when unboundedly many gates can fire simultaneously.

#definition("Parallel circuit classes NC and AC")[
  For $k in NN$:
  + $"NC"^k$ is the class of languages decided by circuit families of polynomial size $n^(O(1))$, depth $O((log n)^k)$, and bounded fan-in ($<= 2$) gates over ${"AND", "OR", "NOT"}$. Set $"NC" := union.big_(k >= 0) "NC"^k$.
  + $"AC"^k$ is defined identically except that $"AND"$ and $"OR"$ gates may have *unbounded fan-in*. Set $"AC" := union.big_(k >= 0) "AC"^k$.
  + $"TC"^k$ augments $"AC"^k$ with unbounded fan-in *majority* gates. For unbounded fan-in families, require polynomially many wires as well as gates.

  These definitions give the *non-uniform* classes unless a uniformity condition is stated. A family is *logspace-uniform* if a deterministic machine on input $1^n$ writes a description of $C_n$ using $O(log n)$ work space.
] <tcs-u2-def-nc-ac>

  The non-uniform circuit classes satisfy $"NC"^k subset.eq "AC"^k subset.eq "TC"^k subset.eq "NC"^(k + 1)$ for each $k >= 0$. An $"AND"$ or $"OR"$ of polynomial fan-in is a balanced binary tree of depth $O(log n)$. Majority has the same depth bound: a tree of carry-save adders reduces polynomially many one-bit summands to two $O(log n)$-bit numbers in $O(log n)$ depth, after which binary addition and comparison to the majority threshold take another $O(log n)$ depth. These replacements are logspace-uniform when the original family is. For the logspace-uniform versions of the circuit classes, the chain extends to
$
  "NC"^0 subset.eq "AC"^0 subset.eq "TC"^0 subset.eq "NC"^1 subset.eq "L" subset.eq "NL" subset.eq "AC"^1 subset.eq "NC"^2 subset.eq dots subset.eq "NC" subset.eq "P".
$
  For $"NC"^1 subset.eq "L"$, traverse the unfolded circuit tree by storing a path of at most $O(log n)$ branch bits and recomputing the current gate from that path; one partial result per level suffices. For $"NL" subset.eq "AC"^1$, repeatedly square the Boolean adjacency matrix of the polynomial-size configuration graph augmented with self-loops (@tcs-u4-prop-path-nl); the self-loops let walks pad shorter paths to the desired length, each squaring has constant depth with unbounded fan-in, and $O(log n)$ squarings suffice. The non-uniform classes need not lie in $"P"$: @tcs-u2-rem-unary-undecidable gives an undecidable language with non-uniform $"NC"^1$ circuits. Extended Note 5 (@p16-note-barriers-lower-bounds) discusses the unconditional separation $"PARITY" in "NC"^1 without "AC"^0$ via H#("\u{00E5}")stad's Switching Lemma.

#key-idea[
  Boolean circuits decouple computation from uniformity: almost all Boolean functions require $Omega(2^n / n)$ gates (Shannon), every polynomial-time Turing machine compiles into an $O(T(n)^2)$-size computation-tableau circuit ($"P" subset.eq "P/poly"$), and placing $"NP"$ inside $"P/poly"$ collapses the Polynomial Hierarchy (Karp--Lipton).
]

#reference-note[
  Circuit universality, Shannon's counting theorem, computation tableaus, Karp--Lipton, and $"NC"/"AC"$ follow Barak [1, Chapters 3--5] and Arora--Barak [4, Chapter 6]. Unconditional lower bounds for $"AC"^0$ are developed in Extended Note 5.
]

== Exercises <tcs-u2-sec-exercises>

#exercise("Linear-size circuit for binary addition \u{25C6}")[
  Construct an $O(n)$-size, $O(n)$-depth circuit adding two $n$-bit integers. Then design a logspace-uniform carry-lookahead circuit achieving $O(n)$ size and $O(log n)$ depth, placing integer addition in logspace-uniform $"NC"^1$.
] <tcs-u2-exer-addition>

#exercise("Exact basis simulation overhead \u{25C6}")[
  Show that every circuit of size $s$ over the full binary basis (all $16$ two-input Boolean functions) can be simulated by a $"NAND"_2$-circuit of size at most $5 s$.
] <tcs-u2-exer-nand>

#exercise("Counting bound for formulas")[
  A *Boolean formula* is a circuit whose underlying DAG is a tree (every gate has fan-out $1$). Show by counting that almost all Boolean functions on $n$ bits require formula size $Omega(2^n / log n)$.
] <tcs-u2-exer-formula-counting>

#exercise("Advice characterization of P/poly \u{25C6}")[
  Prove that $L in "P/poly"$ if and only if there exist a polynomial-time Turing machine $M$ and a sequence of polynomially bounded advice strings $(a_n)_(n >= 0)$ such that $x in L <=> M(x, a_(|x|)) = 1$ for all $x in {0, 1}^*$.
] <tcs-u2-exer-advice>

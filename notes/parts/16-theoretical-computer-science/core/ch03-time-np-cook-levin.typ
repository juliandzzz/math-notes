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

= Time Complexity, P, NP, and Cook--Levin <tcs-u3-chapter>

Part III proved that the Halting Problem is undecidable by diagonalizing over all Turing machines. If we instead restrict every Turing machine to halt within $T(n)$ steps on inputs of length $n$, two foundational questions arise: does granting slightly more time strictly enlarge the class of solvable problems, and is *finding* a solution fundamentally harder than *verifying* one? The first question is settled affirmatively by the Time Hierarchy Theorem; the second is the $"P"$ versus $"NP"$ problem, anchored by the Cook--Levin theorem.

#prerequisites[
  - *Formal Core prerequisites:* Turing machines and universal simulation (#part-ref(<ch05>, [Part III, Chapter 2])), Boolean circuits and computation tableaus (@tcs-u2-thm-p-in-ppoly), and basic graph theory (#part-ref(<dm-g-chapter>, [Part XII, Chapter 2])).
]

#reading-guide((
  ([$"DTIME"$, $"P"$, and Time Hierarchy Theorem], [Arora--Barak [4, #("\u{00A7}")#("\u{00A7}")1.4--1.5, #("\u{00A7}")3.1]; Barak [1, Ch. 11]], [Proved in full]),
  ([$"NP"$, $"coNP"$, verifiers, search-to-decision], [Arora--Barak [4, #("\u{00A7}")#("\u{00A7}")2.1--2.2]; Barak [1, Chs. 12--14]], [Proved in full]),
  ([Karp reductions and Cook--Levin theorem], [Arora--Barak [4, #("\u{00A7}")2.3]; Sipser [2, #("\u{00A7}")7.4]], [Proved in full via circuits + Tseitin]),
  ([Classic $"NP"$-completeness web and Ladner's theorem], [Sipser [2, #("\u{00A7}")7.5]; Arora--Barak [4, #("\u{00A7}")3.3]], [Reductions proved in full; Ladner sketched]),
))

== Time Complexity Classes and the Time Hierarchy Theorem <tcs-u3-sec-dtime>

Unless stated otherwise, our baseline uniform model is the deterministic multi-tape Turing machine (as in #part-ref(<ch05>, [Part III, Chapter 2])). Simulating a $k$-tape machine on a single-tape machine incurs only a quadratic overhead $O(T(n)^2)$, and simulating it on a $2$-tape machine (Hennie--Stearns) incurs only $O(T(n) log T(n))$ overhead, so the class $"P"$ is robust across all reasonable sequential models.

#definition("Time classes DTIME and P")[
  For $T : NN -> NN$, a language $L subset.eq {0, 1}^*$ belongs to $"DTIME"(T(n))$ if there is a multi-tape Turing machine deciding $L$ in at most $O(T(n))$ steps on every input of length $n$. Define
  $
    "P" := union.big_(c >= 1) "DTIME"(n^c), quad "EXP" := union.big_(c >= 1) "DTIME"(2^(n^c)).
  $
  A function $T : NN -> NN$ is *time-constructible* if $T(n) >= n$ and the map $1^n |-> "bin"(T(n))$ is computable in $O(T(n))$ time.
] <tcs-u3-def-dtime>

Standard bounds such as $n^c$, $n log n$, and $2^n$ are time-constructible. Time-constructibility prevents pathological gap phenomena (Borodin's gap theorem) by allowing a universal simulator to clock itself accurately.

#theorem("Deterministic Time Hierarchy Theorem (Hartmanis\u{2013}Stearns)")[
  If $f, g : NN -> NN$ are positive time bounds, $g$ is time-constructible, and $f(n) log(max(2, f(n))) = o(g(n))$, then
  $
    "DTIME"(f(n)) subset.neq "DTIME"(g(n)).
  $
  In particular, $"P" subset.neq "EXP"$.
] <tcs-u3-thm-time-hierarchy>

#proof[
  Use a self-delimiting machine description followed by ignorable padding, so each machine has valid encodings of arbitrarily large length. The diagonal machine $D$, on input $x$ of length $n$:
  + Computes $g(n)$ and prepares a clock of $g(n)$ ticks in $O(g(n))$ time. For example, convert the binary value to a unary clock on a separate tape by repeated binary decrements; starting and ending each decrement at the low bit costs $O(1)$ time amortized.
  + Within this budget, decodes the machine description and simulates the encoded $M$ on $x$, charging one tick per decoding or universal simulation step. It flips the outcome if the simulation halts within the budget and rejects if the description is malformed or the clock expires.

  This runs in $O(g(n))$ time. If a fixed $M$ decided $L(D)$ in time $O(f(n))$, decoding its fixed description takes constant time and the Hennie--Stearns universal simulation takes $O(f(n) log(max(2, f(n))))$ steps, with an overhead constant depending on $M$ but not on the padding. This is less than the clock budget on all sufficiently long inputs, so on a sufficiently long padded encoding of $M$, $D$ disagrees with $M$. Thus $L(D) in "DTIME"(g(n)) without "DTIME"(f(n))$. Taking $f(n) = 2^n$ and $g(n) = 2^(2 n)$ gives a language in $"EXP"$ outside $"P"$.
]

== Nondeterminism, Verifiers, NP, and coNP <tcs-u3-sec-np>

#definition("NP and coNP via polynomial-time verifiers")[
  A language $L subset.eq {0, 1}^*$ belongs to $"NP"$ if there exist a polynomial $p$ and a polynomial-time deterministic Turing machine $V$ (a *verifier*) such that for every $x in {0, 1}^*$,
  $
    x in L quad <=> quad exists y in {0, 1}^(p(|x|)), V(x, y) = 1.
  $
  The string $y$ is called a *certificate* (or *witness*) for $x in L$. Equivalently, $"NP" = union.big_(c >= 1) "NTIME"(n^c)$ where nondeterministic Turing machines branch at each step and accept iff at least one computation path accepts. Define $"coNP" := { overline(L) | L in "NP" }$.
] <tcs-u3-def-np>

The verifier definition makes the fundamental inclusion chain immediate:
$
  "P" subset.eq "NP" inter "coNP" subset.eq "NP" subset.eq "EXP".
$
Indeed, ignoring $y$ puts $"P" subset.eq "NP"$; closure of $"P"$ under complement puts $"P" subset.eq "coNP"$; and enumerating all $2^(p(n))$ certificates $y$ puts $"NP" subset.eq "EXP"$.

#proposition("Search-to-decision self-reducibility for SAT")[
  Let $"SAT"$ be the language of satisfiable propositional CNF formulas. If $"SAT" in "P"$, then there exists a polynomial-time algorithm that, given any CNF formula $phi(x_1, dots, x_n)$, outputs a satisfying assignment whenever one exists.
] <tcs-u3-prop-search-decision>

#proof[
  Let $A$ be a polynomial-time decider for $"SAT"$. On input $phi(x_1, dots, x_n)$, first query $A(phi)$; if it rejects, output "unsatisfiable." Otherwise proceed for $i = 1, dots, n$: substitute $x_i = 0$ into the current formula $phi_(i - 1)$ and query $A(phi_(i - 1)|_(x_i = 0))$. If $A$ accepts, set $a_i := 0$ and $phi_i := phi_(i - 1)|_(x_i = 0)$; otherwise set $a_i := 1$ and $phi_i := phi_(i - 1)|_(x_i = 1)$. By induction, $phi_i$ remains satisfiable at every step, so $(a_1, dots, a_n)$ satisfies $phi$, using $n + 1$ calls to $A$.
]

== Polynomial-Time Reductions and the Cook--Levin Theorem <tcs-u3-sec-cook-levin>

#definition("Karp reduction, NP-hardness, and NP-completeness")[
  A language $A subset.eq {0, 1}^*$ is *polynomial-time many-one reducible* (or *Karp reducible*) to $B subset.eq {0, 1}^*$, written $A <=_p B$, if there exists a polynomial-time computable function $f : {0, 1}^* -> {0, 1}^*$ such that for all $x in {0, 1}^*$,
  $
    x in A quad <=> quad f(x) in B.
  $
  A language $B$ is *$"NP"$-hard* if $A <=_p B$ for every $A in "NP"$, and *$"NP"$-complete* if $B in "NP"$ and $B$ is $"NP"$-hard.
] <tcs-u3-def-karp>

Karp reducibility is reflexive and transitive: if $A <=_p B$ and $B <=_p C$ via $f, g$, then $g compose f$ is polynomial-time computable (a polynomial of a polynomial is a polynomial) and reduces $A$ to $C$. Moreover, if $B$ is $"NP"$-hard and $B in "P"$, then $"P" = "NP"$; if $B in "coNP"$, then $"NP" = "coNP"$.

Let $"CircuitSAT"$ be the language of Boolean circuits $C$ over ${"AND"_2, "OR"_2, "NOT"}$ for which there exists an input $y$ with $C(y) = 1$, and let $"3SAT"$ be the language of satisfiable $3$-CNF formulas (conjunctions of clauses each having at most $3$ literals).

#theorem("Cook\u{2013}Levin theorem")[
  $"CircuitSAT"$, $"SAT"$, and $"3SAT"$ are $"NP"$-complete.
] <tcs-u3-thm-cook-levin>

#proof[
  Use standard explicit encodings of circuits and formulas; reject malformed instances. Membership in $"NP"$ is immediate: an assignment to the circuit inputs or formula variables can be checked by evaluating the circuit or testing every clause.

  *(Step 1: $"CircuitSAT"$ is $"NP"$-hard).* Let $L in "NP"$ have polynomial-time verifier $V(x, y)$ with $|y| = p(|x|)$. Choose a polynomial clock covering the full input length and running time. Given $x in {0, 1}^n$, the uniform tableau simulation of @tcs-u2-thm-p-in-ppoly writes in polynomial time a circuit $C_x$ with $p(n)$ designated inputs (hardwiring the bits of $x$) such that $C_x(y) = V(x, y)$ for all witnesses $y$. Therefore
  $
    x in L <=> exists y in {0, 1}^(p(n)), V(x, y) = 1 <=> exists y, C_x(y) = 1 <=> C_x in "CircuitSAT".
  $

  *(Step 2: $"CircuitSAT" <=_p "3SAT"$ via Tseitin transformation).* Given a Boolean circuit $C$ with $m$ inputs, $c$ constant vertices and $s$ gates, use one Boolean variable $z_v$ for each vertex, treating each input bit as a single source even if many wires use it. Construct a $3$-CNF formula $Phi_C$ containing:
  + For every input vertex $v$: the tautology $(z_v or not z_v)$, so even an unused input is among the formula variables.
  + For every constant vertex $v$: a unit clause $(z_v)$ if its value is $1$, or $(not z_v)$ if its value is $0$.
  + For each $"NOT"$ gate $w = "NOT"(u)$: the $2$-clauses $(z_w or z_u) and (not z_w or not z_u)$, satisfied iff $z_w = not z_u$.
  + For each $"AND"$ gate $w = "AND"(u, v)$: the $3$-CNF $(not z_w or z_u) and (not z_w or z_v) and (z_w or not z_u or not z_v)$, satisfied iff $z_w = z_u and z_v$.
  + For each $"OR"$ gate $w = "OR"(u, v)$: the $3$-CNF $(z_w or not z_u) and (z_w or not z_v) and (not z_w or z_u or z_v)$, satisfied iff $z_w = z_u or z_v$.
  + For the output vertex $w_("out")$: the unit clause $(z_(w_("out")))$.

  The formula has $m + c + s$ variables and at most $m + c + 3 s + 1$ clauses. Writing binary vertex identifiers in these clauses takes polynomial time in the encoded circuit length. A satisfying input $y$ extends uniquely to $Phi_C$ because the constant and gate clauses force all other variables, and the output clause holds exactly when $C(y) = 1$. Thus the reduction preserves the number of satisfying inputs as well as satisfiability. A well-formed $3$-CNF is already a CNF, so reducing $"3SAT"$ to $"SAT"$ just copies well-formed inputs and maps malformed ones to a fixed unsatisfiable formula.
]

== Classic NP-Completeness Reductions and Ladner's Theorem <tcs-u3-sec-karp-web>

Starting from $"3SAT"$, Karp's 1972 paper established that hundreds of core combinatorial and optimization problems across graph theory, algebra, and number theory are $"NP"$-complete.

#theorem("NP-completeness of Independent Set, Vertex Cover, Clique, and 3-Coloring")[
  The following decision problems are $"NP"$-complete:
  + $"INDSET" := { (G, k) | G "has an independent set of size at least" k }$;
  + $"CLIQUE" := { (G, k) | G "has a clique of size at least" k }$;
  + $"VERTEX-COVER" := { (G, k) | G "has a vertex cover of size at most" k }$;
  + $"3-COLOR" := { G | G "admits a proper" 3"-coloring" }$.
] <tcs-u3-thm-karp-graph>

#proof[
  Membership in $"NP"$ is clear for all four (verify the subset or coloring in polynomial time).

  *($"3SAT" <=_p "INDSET"$).* If a clause is empty, return a fixed no-instance. Otherwise pad each shorter clause to three literal occurrences by repetition. For each clause $C_i$ of $phi = C_1 and dots and C_m$, make a triangle $T_i$ with one vertex per occurrence, for a total of $3 m$ vertices. Add an edge between every pair of vertices labeled by complementary literals. An independent set of size $m$ selects exactly one literal per clause with no complementary pair, so setting those literals to $1$ yields a consistent satisfying assignment. Conversely, choosing one true literal per clause from a satisfying assignment produces an independent set of size $m$.

  *($"INDSET" <=_p "CLIQUE"$ and $"INDSET" <=_p "VERTEX-COVER"$).* If $k > |V(G)|$, return a fixed no-instance of the target problem. Otherwise a subset $S subset.eq V(G)$ is independent in $G$ iff it is a clique in the complement graph $overline(G)$, and iff $V(G) without S$ is a vertex cover in $G$. Thus $(G, k) in "INDSET" <=> (overline(G), k) in "CLIQUE" <=> (G, |V(G)| - k) in "VERTEX-COVER"$.

  *($"3SAT" <=_p "3-COLOR"$).* For an empty clause output $K_4$; otherwise pad shorter clauses to three literals by repetition. Use a palette triangle with vertices $T, F, B$, and for each variable add two adjacent literal vertices joined to $B$. Then one literal has color $T$ and the other has color $F$.

  To combine two literal colors, use a fresh triangle with vertices $u, v, z$ and attach its vertices $u, v$ to the two inputs, respectively. If the inputs have the same color, $z$ must have that color; if the inputs differ, any of the three colors is possible at $z$ by choosing the other two colors suitably for $u, v$. For a clause, combine its first two literals, join the intermediate output to $B$, and combine this output with the third literal using a second triangle. Join the final output to $F$ and $B$, forcing $T$. If all literals are false, both triangles force $F$ at their outputs, a contradiction. Otherwise the intermediate output can be chosen to be the Boolean OR of the first two inputs, and then the last output can be $T$. Thus the resulting graph is $3$-colorable exactly when $phi$ is satisfiable.
]

#theorem("NP-completeness of Subset Sum")[
  $"SUBSET-SUM" := { (a_1, dots, a_r; t) in NN^(r + 1) | exists S subset.eq {1, dots, r}, sum_(i in S) a_i = t }$ (with numbers encoded in binary) is $"NP"$-complete.
] <tcs-u3-thm-subset-sum>

#proof[
  Membership in $"NP"$ follows by adding the selected binary integers and comparing with $t$. Given a $3$-CNF formula $phi$ with $n$ variables $x_1, dots, x_n$ and $m$ clauses $C_1, dots, C_m$, construct base-$10$ integers with $n + m$ decimal columns. No carries can occur: at most two numbers contribute to each variable column, and at most five to each clause column (at most three distinct literal contributions plus two slack digits).
  + For each variable $x_i$, create two numbers $y_i, z_i$ having $1$ in column $i$ and $0$ in all other variable columns; in clause column $n + j$, $y_i$ has $1$ iff $x_i in C_j$, and $z_i$ has $1$ iff $not x_i in C_j$.
  + For each clause $C_j$, create two copies of a *slack* number with digit $1$ in column $n + j$ and $0$ elsewhere. The target has digit $3$ in every clause column and $1$ in every variable column.

  Because no column generates a carry, a subset sums to the target $t = 1 dots 1 3 dots 3_(10)$ iff: (i) for every variable $i$, exactly one of $y_i$ or $z_i$ is selected (defining a truth assignment); and (ii) for every clause $j$, the chosen variable numbers contribute between $1$ and $3$ to column $n + j$ (so slack digits from ${0, 1, 2}$ can top the column up to $3$), meaning at least one literal in $C_j$ is true. The binary encoding size is $O((n + m)^2)$.
]

Must every problem in $"NP"$ be either in $"P"$ or $"NP"$-complete? Richard Ladner proved that if $"P" != "NP"$, the complexity landscape inside $"NP"$ is infinitely rich.

#theorem("Ladner's theorem")[
  If $"P" != "NP"$, then there exists an *$"NP"$-intermediate* language $L in "NP" without "P"$ that is not $"NP"$-complete.
] <tcs-u3-thm-ladner>

#proof-sketch[
  Use an unambiguous delimiter to define $"SAT"_h := {phi "#" 1^(|phi|^(h(|phi|))) | phi in "SAT"}$, where $h$ is a slowly growing, polynomial-time computable function on unary lengths. (Encode the extra delimiter by a fixed-length binary code.) Enumerate polynomial-time deciders with explicit clocks and start with $h(0) = 1$. At length $n >= 1$, let $i = h(n - 1)$ and search, in increasing length order, for a disagreement between decider $i$ and $"SAT"_h$ on strings of length less than $n$. Use the already computed table of $h(j)$ for $j < n$ and brute-force SAT to determine the correct answers. Restart the search at each length, allowing $n$ simulated steps with table lookups. Set $h(n) = i + 1$ if a discrepancy was found, and $h(n) = i$ otherwise. Computing the table through $n$ takes polynomial time in $n$. Checking the padding length (capping powers at the input length plus one) and guessing a satisfying assignment put $"SAT"_h$ in $"NP"$.

  If $h$ stabilized at $i$, then $"SAT"$ would reduce in polynomial time to $"SAT"_h$ by padding with a fixed exponent, so $"SAT"_h$ could not be decided by decider $i$. A fixed disagreement would eventually be found in the expanding search, contradicting stabilization. Thus $h$ is unbounded, and each decider is eventually ruled out by a discrepancy that remains valid since the padding exponent used for that input never changes.

  Finally, if a polynomial-time reduction from $"SAT"$ to $"SAT"_h$ existed, apply it to a formula of length $n$ and check whether the result is correctly padded. If so, its underlying formula has length less than $n$ for all sufficiently large $n$: once $h$ exceeds the degree of the reduction's time bound, padding a formula of length at least $n$ would produce more bits than the reduction can output. Evaluating the shorter SAT instance recursively, with finitely many short cases handled directly, would decide $"SAT"$ in polynomial time, contradicting $"P" != "NP"$. See Arora--Barak [4, Theorem 3.3].
]

#key-idea[
  Self-clocked diagonalization separates deterministic time classes ($"DTIME"(f) subset.neq "DTIME"(g)$ when $f log(max(2, f)) = o(g)$). Nondeterminism is equivalently polynomial-time certificate verification ($"NP"$), and computation tableaus + Tseitin encoding prove Cook--Levin: $"CircuitSAT"$, $"SAT"$, and $"3SAT"$ are universal complete problems for $"NP"$, linking the fate of $"P" = "NP"$ to hundreds of discrete optimization problems.
]

#reference-note[
  The Time Hierarchy Theorem, $"NP"$/$"coNP"$, Cook--Levin, Karp reductions, and Ladner's theorem follow Arora--Barak [4, Chapters 1--3], Barak [1, Chapters 11--14], and Sipser [2, Chapters 7 and 9].
]

== Exercises <tcs-u3-sec-exercises>

#exercise("NP = coNP from a single complete problem \u{25C6}")[
  Prove that if there exists an $"NP"$-complete language $L$ such that $L in "coNP"$, then $"NP" = "coNP"$.
] <tcs-u3-exer-np-conp>

#exercise("2SAT is in P \u{25C6}")[
  Reject any empty clause, and represent a unit clause $(u)$ as $(u or u)$. Reduce $"2SAT"$ to directed graph reachability via the *implication graph* (edges $not u -> v$ and $not v -> u$ for each clause $(u or v)$), and prove that, after these preliminaries, the formula is satisfiable if and only if no variable $x$ lies in the same strongly connected component as $not x$.
] <tcs-u3-exer-2sat>

#exercise("Padding argument: P = NP implies EXP = NEXP \u{25C6}")[
  Use a padding argument (appending $2^(|x|^c)$ dummy symbols) to prove that if $"P" = "NP"$, then $"EXP" = "NEXP"$.
] <tcs-u3-exer-padding>

#exercise("Unary NP-complete language (Berman\u{2013}Mahaney context)")[
  Explain why $"SUBSET-SUM"$ ceases to be $"NP"$-complete (assuming $"P" != "NP"$) when all input integers are encoded in *unary* rather than binary, by giving a polynomial-time dynamic-programming algorithm in the unary input length.
] <tcs-u3-exer-unary-subset-sum>

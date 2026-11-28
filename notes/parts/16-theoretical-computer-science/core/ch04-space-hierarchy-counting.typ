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

= Space Complexity, the Polynomial Hierarchy, and Counting <tcs-u4-chapter>

Time cannot be reused once elapsed, whereas memory can be erased and overwritten indefinitely. This fundamental physical asymmetry makes space complexity behave very differently from time complexity: nondeterminism incurs only a *quadratic* space penalty (Savitch), nondeterministic logspace is closed under *complement* (Immerman--Szelepcs#("\u{00E9}")nyi), and alternating quantifiers of unbounded depth characterize polynomial space exactly ($"TQBF"$). At the same time, fixing the number of quantifier alternations defines the Polynomial Hierarchy $"PH"$, while counting solutions rather than merely testing existence leads to $"#P"$.

#prerequisites[
  - *Formal Core prerequisites:* Time complexity, $"P"$, $"NP"$, and Cook--Levin (Chapter 3); directed graphs and reachability (#part-ref(<dm-g-chapter>, [Part XII, Chapter 2])).
]

#reading-guide((
  ([$"DSPACE"$, $"L"$, $"NL"$, $"PSPACE"$, configuration graphs], [Arora--Barak [4, #("\u{00A7}")#("\u{00A7}")4.1--4.2]; Barak [1, Ch. 15]], [Proved in full]),
  ([Savitch's theorem ($"NSPACE"(s) subset.eq "DSPACE"(s^2)$)], [Arora--Barak [4, Theorem 4.14]; Sipser [2, #("\u{00A7}")8.1]], [Proved in full]),
  ([$"PATH"$ completeness and Immerman--Szelepcs#("\u{00E9}")nyi ($"NL" = "coNL"$)], [Arora--Barak [4, #("\u{00A7}")4.3]; Sipser [2, #("\u{00A7}")8.6]], [Proved in full]),
  ([$"TQBF"$ and $"PSPACE"$-completeness], [Arora--Barak [4, #("\u{00A7}")4.2]; Sipser [2, #("\u{00A7}")8.3]], [Proved in full]),
  ([Polynomial Hierarchy $"PH"$ and counting $"#P"$], [Arora--Barak [4, Chs. 5 and 17]], [Definitions, collapse lemmas, and Toda/Valiant overview]),
))

== Space Complexity Classes and Configuration Graphs <tcs-u4-sec-space>

To measure sublinear memory such as $O(log n)$, we use Turing machines with a *read-only* input tape whose head stays between the input endmarkers, and one or more *read-write* work tapes. Only cells visited on the work tapes count toward space.

#definition("Space complexity classes L, NL, and PSPACE")[
  For $S : NN -> NN$ with $S(n) >= log_2 n$, let $"DSPACE"(S(n))$ (resp. $"NSPACE"(S(n))$) be the class of languages decided by deterministic (resp. nondeterministic) Turing machines using $O(S(n))$ work-tape cells on inputs of length $n$. Define
  $
    "L" := "DSPACE"(log n), quad "NL" := "NSPACE"(log n), quad "PSPACE" := union.big_(c >= 1) "DSPACE"(n^c).
  $
  A function $S(n) >= log n$ is *space-constructible* if $1^n |-> "bin"(S(n))$ is computable in $O(S(n))$ space.
] <tcs-u4-def-space>

The key structural tool in space complexity is the *configuration graph* $G_(M, x)$ of a machine $M$ on input $x$ of length $n$: vertices are machine configurations (control state, input-head position, work-tape contents, work-head position), and directed edges $u -> v$ represent single transition steps. Since a configuration of an $S(n)$-space machine is specified by $O(S(n)) + log n = O(S(n))$ bits, $G_(M, x)$ has at most $2^(c S(n))$ vertices for a constant $c$ depending only on $M$.

#proposition("Fundamental time\u{2013}space inclusions and Space Hierarchy")[
  For every space-constructible $S(n) >= log n$:
  + $"DTIME"(S(n)) subset.eq "DSPACE"(S(n)) subset.eq "NSPACE"(S(n)) subset.eq "DTIME"(2^(O(S(n))))$.
  + *(Space Hierarchy Theorem)* If $f(n) = o(g(n))$ and $g(n) >= log n$ is space-constructible, then $"DSPACE"(f(n)) subset.neq "DSPACE"(g(n))$.
  Consequently, $"L" subset.eq "NL" subset.eq "P" subset.eq "NP" subset.eq "PSPACE" subset.eq "EXP"$ and $"L" subset.neq "PSPACE"$.
] <tcs-u4-prop-time-space>

#proof[
  In $t$ steps a machine touches at most $t$ work cells, giving $"DTIME"(S) subset.eq "DSPACE"(S)$. Conversely, $x in L(M)$ iff an accepting configuration is reachable from the start configuration in $G_(M, x)$; breadth-first search on the $2^(O(S(n)))$-vertex graph $G_(M, x)$ runs in $2^(O(S(n)))$ deterministic time, giving $"NSPACE"(S) subset.eq "DTIME"(2^(O(S)))$ (and in particular $"NL" subset.eq "P"$ and $"PSPACE" subset.eq "EXP"$).

  For the Space Hierarchy Theorem, use self-delimiting machine descriptions with arbitrary padding, as in @tcs-u3-thm-time-hierarchy. On a valid input $x$ encoding $M$, compute $g(n)$ and simulate $M(x)$ with a budget of $O(g(n))$ bits for its encoded configuration, reading the transition table from the description on the input tape. Stop with rejection if the budget would be exceeded or if $M$ has not halted after $2^(C g(n))$ simulated steps, for a fixed $C$ large enough to cover all distinct encoded configurations within budget; an $O(g(n))$-bit counter suffices. If $M$ does halt within both bounds, flip its answer. Reject malformed inputs.

  For a fixed $M$ using $O(f(n))$ work cells, its configurations need only $O(f(n) + log n)$ bits, with a fixed coefficient on the work-tape term. Reserve room for the input-head index separately; since $f(n) = o(g(n))$ and $g(n) >= log n$, such an $M$ fits on every sufficiently long padded encoding. If it is a decider, no configuration repeats on its run, so the step counter does not expire. Thus the simulator uses $O(g(n))$ space and its language disagrees with every $O(f(n))$-space decider.
]

== Savitch's Theorem <tcs-u4-sec-savitch>

Can nondeterministic space be simulated deterministically without an exponential blowup? Walter Savitch showed that reachability in an $N$-vertex directed graph can be decided in $O((log N)^2)$ deterministic space via recursive midpoint guessing.

#theorem("Savitch's theorem")[
  For every space-constructible function $S(n) >= log_2 n$,
  $
    "NSPACE"(S(n)) subset.eq "DSPACE"(S(n)^2).
  $
  In particular, $"NPSPACE" = "PSPACE"$.
] <tcs-u4-thm-savitch>

#proof[
  Let $M$ be a nondeterministic $S(n)$-space machine. In its configuration graph $G_(M, x)$, add one distinguished sink $c_("acc")$ and edges to it from all accepting configurations. This avoids needing to normalize the work tapes and all head positions. The graph still has at most $2^b$ vertices for $b = O(S(n))$ configuration bits, and adjacency is testable in $O(S(n))$ space. Define $"REACH"(u, v, i)$ to test for a path of length at most $2^i$:
  + If $i = 0$: return $1$ iff $u = v$ or $(u, v)$ is an edge of $G_(M, x)$, including the added edges to $c_("acc")$.
  + If $i > 0$: loop over all vertices $w$ of $G_(M, x)$; for each $w$, first compute $"REACH"(u, w, i - 1)$ and, *reusing the same work space*, compute $"REACH"(w, v, i - 1)$. Return $1$ if both succeed for some $w$, else $0$.

  By induction on $i$, a path of length at most $2^i$ can be split at a vertex $w$ into two paths each of length at most $2^(i - 1)$ for $i > 0$; conversely, concatenate two such paths. Since reachability has a witness path with no repeated vertex, invoke $"REACH"(c_("start"), c_("acc"), b)$. The depth is $O(S(n))$, and each frame stores $(u, v, w, i)$ in $O(S(n))$ bits; the second subcall reuses the space of the first. The total is $O(S(n)^2)$ space.
]

== Logspace Reductions, PATH, and Immerman--Szelepcs#("\u{00E9}")nyi <tcs-u4-sec-nl>

To study completeness inside $"P"$ (such as $"NL"$), polynomial-time reductions are too strong because every nontrivial language in $"P"$ reduces to every other. Instead, we restrict reductions to *logspace-computable* functions (using an $O(log n)$-space work tape and a write-only output tape; written $A <=_L B$). Logspace reductions compose because the downstream machine recomputes each bit of the intermediate output on the fly rather than storing it.

#proposition("PATH is NL-complete")[
  The directed $s$-$t$ reachability language $"PATH" := { (G, s, t) | G "has a directed path from" s "to" t }$ is $"NL"$-complete under logspace reductions.
] <tcs-u4-prop-path-nl>

#proof[
  To see $"PATH" in "NL"$, maintain the current vertex $v$ (initially $s$) and a step counter from $0$ to $|V(G)|$ in $O(log |V|)$ bits, nondeterministically guessing an outgoing neighbor at each step and accepting if $t$ is reached. Conversely, for $L in "NL"$, fix an $O(log n)$-space NTM $M$ deciding $L$. Given $x$, enumerate the polynomially many configuration vertices and the distinguished sink $c_("acc")$ from @tcs-u4-thm-savitch. Use $O(log n)$ space to test adjacency for each pair and output the edges, including all edges from accepting configurations to the sink. Output $s = c_("start")$ and $t = c_("acc")$.
]

Whether $"NP" = "coNP"$ remains wide open. Remarkably, for *nondeterministic space*, Neil Immerman and R#("\u{00F3}")bert Szelepcs#("\u{00E9}")nyi proved independently in 1987 that nondeterministic space classes are closed under complement!

#theorem("Immerman\u{2013}Szelepcs\u{00E9}nyi theorem")[
  For every space-constructible function $S(n) >= log_2 n$, $"NSPACE"(S(n)) = "coNSPACE"(S(n))$. In particular, $"NL" = "coNL"$.
] <tcs-u4-thm-immerman-szelepcsenyi>

#proof[
  By @tcs-u4-prop-path-nl (and scaling to $S(n)$ via configuration graphs), it suffices to show $overline("PATH") in "NL"$: given a directed graph $G = (V, E)$ on $n = |V|$ vertices and $s, t in V$, nondeterministically certify that $t$ is *not* reachable from $s$ in $O(log n)$ space.

  For $0 <= i <= n$, let $R_i subset.eq V$ be the set of vertices reachable from $s$ in at most $i$ steps, and let $c_i := |R_i|$. Clearly $c_0 = 1$ ($R_0 = {s}$). We compute $c_0, c_1, dots, c_n$ iteratively by *inductive counting*:

  *(Step 1: Certifying $v in.not R_(i + 1)$ given $c_i$).* Suppose we know the exact integer $c_i$. To verify that a candidate vertex $v$ is *not* in $R_(i + 1)$, maintain a counter $"seen" := 0$ and loop deterministically over every vertex $u in V$ in canonical order. For each $u$, nondeterministically guess whether $u in R_i$:
  + If we guess $u in R_i$, nondeterministically verify a path of length $<= i$ from $s$ to $u$ (abort and reject if verification fails); if verified, increment $"seen"$ and check that $u != v$ and $(u, v) in.not E$ (if $u = v$ or $(u, v) in E$, reject because $v in R_(i + 1)$).
  + If we guess $u in.not R_i$, simply proceed to the next $u$.
  After scanning all $u in V$, verify $"seen" = c_i$ (reject if not). Because no vertex outside $R_i$ can pass the reachability check, reaching $"seen" = c_i$ *guarantees* that every single element of $R_i$ was visited and checked to have no $0$- or $1$-step edge to $v$. Thus at least one nondeterministic branch accepts iff $v in.not R_(i + 1)$!

  *(Step 2: Computing $c_(i + 1)$ from $c_i$).* Initialize $c_(i + 1) := 0$. Loop deterministically over every $v in V$. For each $v$, nondeterministically guess whether $v in R_(i + 1)$ (verify a path of length $<= i + 1$ and increment $c_(i + 1)$) or $v in.not R_(i + 1)$ (run Step 1 using $c_i$ to certify non-membership). If any branch guesses wrongly, it rejects; the unique truthful sequence of guesses computes the exact value $c_(i + 1)$ using only $O(log n)$ bits for counters and current vertices.

  *(Step 3: Deciding $t in.not R_n$).* Once $c_n$ is known, scan the vertices once more, guessing and verifying exactly $c_n$ distinct members of $R_n$ as in Step 1, and reject any branch that verifies $t$ or fails to verify that count. Because every reachable vertex has a simple path of length less than $n$, this accepts on some branch exactly when $t$ is unreachable. For general $S(n)$, run the same algorithm on the implicit configuration graph: vertex indices, path counters, and adjacency tests use $O(S(n))$ space.
]

== TQBF and PSPACE-Completeness <tcs-u4-sec-pspace>

A *totally quantified Boolean formula* (TQBF) is a closed formula $Psi = Q_1 x_1 Q_2 x_2 dots Q_m x_m phi(x_1, dots, x_m)$ where each $Q_i in {exists, forall}$ and $phi$ is a quantifier-free propositional formula. Let $"TQBF"$ be the language of true TQBFs.

#theorem("Stockmeyer\u{2013}Meyer theorem (TQBF is PSPACE-complete)")[
  $"TQBF"$ is $"PSPACE"$-complete under polynomial-time (indeed logspace) reductions.
] <tcs-u4-thm-tqbf>

#proof[
  *($"TQBF" in "PSPACE"$).* Evaluate $Psi = Q_1 x_1 dots Q_m x_m phi$ recursively by stripping the outermost quantifier $Q_1 x_1$, evaluating $Psi|_(x_1 = 0)$ and (reusing the same work space) $Psi|_(x_1 = 1)$, and returning their disjunction (if $Q_1 = exists$) or conjunction (if $Q_1 = forall$). The recursion depth is $m$, and each level stores $1$ bit for $x_i$ plus $1$ bit for the first branch's result, taking $O(m + |Psi|)$ space.

  *($"PSPACE"$-hardness).* Let $L in "PSPACE"$ have a deterministic machine $M$ with a fixed polynomial space bound. Encode its bounded configurations, including the accepting sink of @tcs-u4-thm-savitch, as $b$-bit strings for a polynomial $b$ in $n = |x|$. Then $x in L$ iff $c_("acc")$ is reachable from $c_("start")$ in at most $2^b$ steps. We express this with QBFs $psi_i(u, v)$ for reachability within $2^i$ steps.

  Let $psi_0(u, v)$ assert bitwise equality or adjacency. The adjacency formula is a disjunction over transition rules and possible current head positions. Each term asserts the matching control state and scanned symbols, the required changes to state, heads and written cells, and equality of all unchanged tape cells. The input symbol at a specified position is read directly from $x$ when writing the term. Include an extra clause of the disjunction for edges from accepting configurations to the sink. There are only polynomially many terms because the numbers of tapes and transition rules are fixed.

  Two separate recursive calls would double the formula at each level. Instead, universally select which of the two required pairs to test in a single recursive call:
  $
    psi_i(u, v) := exists w forall u' forall v', [((u' = u and v' = w) or (u' = w and v' = v)) => psi_(i - 1)(u', v')].
  $
  Here each quantified block binds a fresh $b$-bit vector. The guard singles out exactly the pairs $(u, w)$ and $(w, v)$, so induction proves the reachability claim. Move inner quantifiers to the front, since their variables are fresh and do not occur in the outer guards. This leaves a nested chain of $b$ quantifier-free guards and one copy of $psi_0$, hence polynomial length even with explicit variable names. Substitute the start and sink bits for the free endpoint vectors.

  A logspace transducer writes the quantifier prefix and then the guarded matrix, using counters for layers and bit positions to name variables. It streams the base disjunction by enumerating the fixed transition rules and head positions, and scans $x$ as needed to recover input symbols and encode the initial configuration. All counters range over polynomially many positions, and no recursive formula needs to be stored. The result is a closed prenex TQBF true exactly when $M$ accepts $x$.
]

== The Polynomial Hierarchy and Counting Complexity <tcs-u4-sec-ph-sharpp>

Whereas $"TQBF"$ allows $O(n)$ quantifier alternations, fixing the number of alternations to a constant $k$ defines a stratified hierarchy between $"NP"$ and $"PSPACE"$.

#definition("Polynomial Hierarchy (PH)")[
  For each $k >= 1$, a language $L subset.eq {0, 1}^*$ belongs to $Sigma_k^p$ if there exist a polynomial $p$ and a polynomial-time machine $V$ such that
  $
    x in L <=> exists y_1 forall y_2 dots Q_k y_k, V(x, y_1, dots, y_k) = 1,
  $
  where each $y_i in {0, 1}^(p(|x|))$ and quantifiers alternate starting with $exists$. Define $Pi_k^p := { overline(L) | L in Sigma_k^p }$ (alternating quantifiers starting with $forall$), $Sigma_0^p = Pi_0^p := "P"$, and
  $
    "PH" := union.big_(k >= 0) Sigma_k^p = union.big_(k >= 0) Pi_k^p.
  $
] <tcs-u4-def-ph>

Equivalently, via oracle Turing machines (machines allowed unit-cost membership queries to an oracle $O$), $Sigma_1^p = "NP"$, $Pi_1^p = "coNP"$, and $Sigma_(k + 1)^p = "NP"^(Sigma_k^p)$ for every $k >= 0$.

#proposition("Collapse property of the Polynomial Hierarchy")[
  If $Sigma_k^p = Pi_k^p$ for some $k >= 1$, then $"PH" = Sigma_k^p$ (the hierarchy collapses to the $k$-th level). In particular, if $"P" = "NP"$, then $"PH" = "P"$.
] <tcs-u4-prop-ph-collapse>

#proof[
  Suppose $Sigma_k^p = Pi_k^p$. We show $Sigma_(k + 1)^p = Sigma_k^p$; induction on $j >= k$ then gives $Sigma_j^p = Sigma_k^p$ for all $j >= k$. Take any $L in Sigma_(k + 1)^p$, written as $x in L <=> exists y_1, (x, y_1) in A$ where $A in Pi_k^p$. By hypothesis $A in Sigma_k^p$, so $(x, y_1) in A <=> exists y'_1 forall y'_2 dots Q_k y'_k, V(x, y_1, y'_1, dots, y'_k) = 1$. Merging the two adjacent existential quantifiers $exists y_1 exists y'_1$ into a single block $exists (y_1, y'_1)$ puts $L in Sigma_k^p$.
]

Beyond decision problems, many combinatorial tasks ask *how many* witnesses exist.

#definition("Counting class #P")[
  A function $f : {0, 1}^* -> NN$ belongs to $"#P"$ if there exist a polynomial $p$ and a polynomial-time verifier $V$ such that for all $x in {0, 1}^*$,
  $
    f(x) = |{ y in {0, 1}^(p(|x|)) | V(x, y) = 1 }|.
  $
  A function $f$ is *$"#P"$-hard* if $"#P" subset.eq "FP"^f$ (every $"#P"$ function is computable in polynomial time with oracle access to $f$), and *$"#P"$-complete* if $f in "#P"$ and $f$ is $"#P"$-hard.
] <tcs-u4-def-sharpp>

The tableau and Tseitin reductions in @tcs-u3-thm-cook-levin are *parsimonious*: each accepting verifier witness, including any bits ignored by the verifier, gives exactly one satisfying assignment to the resulting CNF. This proves $"#P"$-hardness of $"#SAT"$ (counting satisfying assignments of a CNF formula). Membership in $"#P"$ follows by guessing an assignment to the formula variables and requiring any excess witness bits to be zero. Two landmark theorems reveal the extraordinary power of counting:
- *Valiant's theorem (1979):* Computing the *permanent* $"perm"(A) := sum_(sigma in S_n) product_(i = 1)^n A_(i, sigma(i))$ of a $0$-$1$ matrix $A$ (equivalently, counting perfect matchings in a bipartite graph) is $"#P"$-complete---even though *testing existence* of a perfect matching lies in $"P"$ (#part-ref(<dm-g-chapter>, [Part XII, Chapter 2])) and computing the *determinant* lies in $"P"$ (even $"NC"^2$).
- *Toda's theorem (1991):* $"PH" subset.eq "P"^("#P")$---a single oracle to a $"#P"$-complete counting function is at least as powerful as the entire Polynomial Hierarchy (proved via Valiant--Vazirani isolation and parity-amplifying polynomials; see Arora--Barak [4, Theorem 17.14]).

#key-idea[
  Because space is reusable, configuration-graph divide-and-conquer simulates nondeterministic space in quadratic deterministic space (Savitch), inductive counting closes nondeterministic space under complement ($"NL" = "coNL"$), and sharing the recursive formula makes $"TQBF"$ complete for $"PSPACE"$. Bounded alternation defines $"PH"$, which collapses if $Sigma_k^p = Pi_k^p$ for some $k$ and is dominated by counting ($"#P"$).
]

#reference-note[
  Space complexity, Savitch, Immerman--Szelepcs#("\u{00E9}")nyi, $"TQBF"$, $"PH"$, Valiant's theorem, and Toda's theorem follow Arora--Barak [4, Chapters 4, 5, and 17], Barak [1, Chapter 15], and Sipser [2, Chapter 8].
]

== Exercises <tcs-u4-sec-exercises>

#exercise("Logspace composition \u{25C6}")[
  Prove that if $f$ and $g$ are logspace-computable functions, then $g compose f$ is logspace-computable, and deduce that logspace reducibility $<=_L$ is transitive.
] <tcs-u4-exer-logspace-comp>

#exercise("2SAT is NL-complete \u{25C6}")[
  Using @tcs-u3-exer-2sat, @tcs-u4-prop-path-nl, and @tcs-u4-thm-immerman-szelepcsenyi, prove that $"2SAT"$ is $"NL"$-complete under logspace reductions.
] <tcs-u4-exer-2sat-nl>

#exercise("Exact PH collapse under PSPACE = PH \u{25C6}")[
  Show that if $"PH" = "PSPACE"$, then $"PH"$ collapses to some finite level $Sigma_k^p$.
] <tcs-u4-exer-ph-pspace>

#exercise("Permanent modulo 2")[
  Explain why computing $"perm"(A) mod 2$ for a $0$-$1$ matrix $A$ is in $"P"$, even though computing $"perm"(A)$ over $ZZ$ is $"#P"$-complete.
] <tcs-u4-exer-perm-mod2>

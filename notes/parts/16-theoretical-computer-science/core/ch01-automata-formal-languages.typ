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

= Finite Automata and Formal Languages <tcs-u1-chapter>

Part III introduced Turing machines as a mathematical model of arbitrary algorithms, equipped with an unbounded read-write tape. Before analyzing how much time or space a Turing machine consumes, it is illuminating to strip memory down to its bare minimum: a machine that scans its input string from left to right in a single pass and remembers only a *finite* number of states, independent of the input length $n$. What languages can such a finite-memory device recognize, how do we certify that a language requires unbounded memory, and what sits strictly between finite automata and Turing machines?

#prerequisites[
  - *Formal Core prerequisites:* Sets, relations, equivalence classes, and induction (Part I); Turing machines and decidability (#part-ref(<ch05>, [Part III, Chapter 2])).
  - *Informal intuition:* Basic familiarity with regular expressions and recursive grammars in programming languages.
]

#reading-guide((
  ([DFAs, NFAs, subset construction], [Sipser [2, #("\u{00A7}")#("\u{00A7}")1.1--1.2]; Barak [1, Ch. 6]], [Proved in full]),
  ([Regular expressions and Kleene equivalence], [Sipser [2, #("\u{00A7}")1.3]], [Stated with proof sketch]),
  ([Myhill--Nerode theorem and minimization], [Hopcroft--Motwani--Ullman [3, #("\u{00A7}")4.4]; Sipser [2, Ex. 1.52]], [Proved in full]),
  ([Pumping lemma and non-regularity], [Sipser [2, #("\u{00A7}")1.4]], [Proved in full]),
  ([Context-free grammars, PDAs, Chomsky hierarchy], [Sipser [2, Ch. 2]], [Definitions, CYK/pumping, and hierarchy comparison]),
))

== Alphabets, Languages, and Deterministic Finite Automata <tcs-u1-sec-dfa>

Throughout Part XVI, an *alphabet* is a finite nonempty set $Sigma$. The free monoid $Sigma^*$ consists of all finite strings over $Sigma$, with the empty string $epsilon$ as identity and concatenation $u v$ as associative product; $|w|$ denotes the length of $w in Sigma^*$. A *language* over $Sigma$ is a subset $L subset.eq Sigma^*$.

#definition("Deterministic finite automaton (DFA)")[
  A *deterministic finite automaton* is a $5$-tuple $M = (Q, Sigma, delta, q_0, F)$ where:
  + $Q$ is a finite set of *states*;
  + $Sigma$ is a finite *input alphabet*;
  + $delta : Q times Sigma -> Q$ is the *transition function*;
  + $q_0 in Q$ is the *start state*;
  + $F subset.eq Q$ is the set of *accepting states*.

  The *extended transition function* $hat(delta) : Q times Sigma^* -> Q$ is defined recursively by $hat(delta)(q, epsilon) = q$ and $hat(delta)(q, w a) = delta(hat(delta)(q, w), a)$ for $w in Sigma^*$ and $a in Sigma$. The *language recognized by $M$* is
  $
    L(M) := { w in Sigma^* | hat(delta)(q_0, w) in F }.
  $
  A language $L subset.eq Sigma^*$ is *regular* if $L = L(M)$ for some DFA $M$.
] <tcs-u1-def-dfa>

By induction on $|v|$, the extended transition function is a right monoid action of $Sigma^*$ on $Q$: $hat(delta)(q, u v) = hat(delta)(hat(delta)(q, u), v)$ for all $q in Q$ and $u, v in Sigma^*$.

#example("Divisibility in binary and parity")[
  Let $Sigma = {0, 1}$. The language $L_3$ of binary strings representing integers divisible by $3$ (with $epsilon$ representing $0$) is recognized by a $3$-state DFA $M_3$ with $Q = {0, 1, 2}$, $q_0 = 0$, $F = {0}$, and transition $delta(r, b) = (2 r + b) mod 3$. Reading a new bit $b$ updates the running value $n$ to $2 n + b$, so by induction $hat(delta)(0, w)$ equals the numerical value of $w$ modulo $3$.
] <tcs-u1-ex-mod3>

Regular languages enjoy strong algebraic closure properties.

#proposition("Boolean closure of regular languages")[
  If $L_1, L_2 subset.eq Sigma^*$ are regular, then $overline(L_1) := Sigma^* without L_1$, $L_1 union L_2$, and $L_1 inter L_2$ are regular.
] <tcs-u1-prop-boolean-closure>

#proof[
  Let $M_i = (Q_i, Sigma, delta_i, q_(0, i), F_i)$ recognize $L_i$ for $i in {1, 2}$.
  For complementation, define $overline(M_1) := (Q_1, Sigma, delta_1, q_(0, 1), Q_1 without F_1)$; then $hat(delta)_1(q_(0, 1), w) in Q_1 without F_1$ if and only if $w in.not L_1$.
  For union and intersection, form the *product automaton* $M = (Q_1 times Q_2, Sigma, delta, (q_(0, 1), q_(0, 2)), F)$ with $delta((p, q), a) := (delta_1(p, a), delta_2(q, a))$. By induction on $|w|$, $hat(delta)((q_(0, 1), q_(0, 2)), w) = (hat(delta)_1(q_(0, 1), w), hat(delta)_2(q_(0, 2), w))$. Choosing $F = F_1 times F_2$ yields $L(M) = L_1 inter L_2$, and choosing $F = (F_1 times Q_2) union (Q_1 times F_2)$ yields $L(M) = L_1 union L_2$.
]

== Nondeterminism and the Subset Construction <tcs-u1-sec-nfa>

Allowing an automaton to branch into multiple next states---or transition without consuming a symbol---makes constructions for concatenation and Kleene star transparent, yet adds no recognition power.

#definition("Nondeterministic finite automaton (NFA)")[
  A *nondeterministic finite automaton* is a $5$-tuple $N = (Q, Sigma, delta, q_0, F)$ where $delta : Q times (Sigma union {epsilon}) -> cal(P)(Q)$. For $S subset.eq Q$, let $E(S)$ denote the *$epsilon$-closure* of $S$, the smallest subset of $Q$ containing $S$ and closed under $q in E(S) => delta(q, epsilon) subset.eq E(S)$. Define $hat(delta) : cal(P)(Q) times Sigma^* -> cal(P)(Q)$ recursively by
  $
    hat(delta)(S, epsilon) = E(S), quad hat(delta)(S, w a) = E(union.big_(q in hat(delta)(S, w)) delta(q, a)).
  $
  The language recognized by $N$ is $L(N) := { w in Sigma^* | hat(delta)({q_0}, w) inter F != emptyset }$.
] <tcs-u1-def-nfa>

#theorem("Rabin\u{2013}Scott subset construction")[
  Every NFA $N = (Q, Sigma, delta, q_0, F)$ has an equivalent DFA $D$ with at most $2^(|Q|)$ states such that $L(D) = L(N)$. Consequently, a language is recognized by an NFA if and only if it is regular.
] <tcs-u1-thm-subset-construction>

#proof[
  Every DFA is trivially an NFA with singleton transitions and empty $epsilon$-transitions. Conversely, given $N = (Q, Sigma, delta, q_0, F)$, define the DFA $D = (cal(P)(Q), Sigma, delta_D, E({q_0}), F_D)$ where
  $
    delta_D(S, a) := E(union.big_(q in S) delta(q, a)), quad F_D := { S subset.eq Q | S inter F != emptyset }.
  $
  We prove by induction on $|w|$ that $hat(delta)_D(E({q_0}), w) = hat(delta)_N({q_0}, w)$ for every $w in Sigma^*$. For $w = epsilon$, both sides equal $E({q_0})$. Assuming the claim for $w$, for any $a in Sigma$,
  $
    hat(delta)_D(E({q_0}), w a) = delta_D(hat(delta)_D(E({q_0}), w), a) = E(union.big_(q in hat(delta)_N({q_0}, w)) delta(q, a)) = hat(delta)_N({q_0}, w a).
  $
  Therefore $w in L(D) <=> hat(delta)_D(E({q_0}), w) inter F != emptyset <=> w in L(N)$, and $|cal(P)(Q)| = 2^(|Q|)$.
]

#remark("Exponential blowup is tight")[
  For any $k >= 1$, the language $L_k := { w in {0, 1}^* | "the" k"-th symbol from the end of" w "is" 1 }$ is recognized by an NFA with $k + 1$ states (guess the $k$-th position from the end and verify $k - 1$ remaining symbols), whereas any DFA for $L_k$ requires at least $2^k$ states by @tcs-u1-thm-myhill-nerode below.
] <tcs-u1-rem-nfa-blowup>

Given languages $A, B subset.eq Sigma^*$, their *concatenation* is $A B := { u v | u in A, v in B }$ and the *Kleene star* is $A^* := union.big_(k >= 0) A^k$ with $A^0 = {epsilon}$.

#theorem("Kleene's theorem (regular expressions)")[
  The class of regular languages over $Sigma$ is the smallest collection of languages containing $emptyset$, ${epsilon}$, and ${a}$ for each $a in Sigma$, and closed under union, concatenation, and Kleene star.
] <tcs-u1-thm-kleene>

#proof-sketch[
  Closure of NFA-recognizable languages under union, concatenation, and star follows by standard $epsilon$-transition wiring (Thompson's construction), so every regular expression denotes a regular language by @tcs-u1-thm-subset-construction. Conversely, given a DFA with states ${1, dots, n}$, let $R_(i, j)^(k)$ denote the language of strings taking state $i$ to state $j$ without passing through any intermediate state $> k$. Base languages $R_(i, j)^(0)$ are finite unions of single letters (and $epsilon$ when $i = j$), and the dynamic-programming recurrence
  $
    R_(i, j)^(k) = R_(i, j)^(k - 1) union R_(i, k)^(k - 1) (R_(k, k)^(k - 1))^* R_(k, j)^(k - 1)
  $
  expresses $L(M) = union.big_(j in F) R_(q_0, j)^(n)$ as a regular expression. See Sipser [2, Theorem 1.54].
]

== Myhill--Nerode Theorem and Minimal Automata <tcs-u1-sec-myhill-nerode>

How can we characterize regularity *intrinsically*---without mentioning any automaton---and determine the exact minimum number of states needed to recognize $L$? The answer is an algebraic equivalence relation on strings.

#definition("Nerode indistinguishability relation")[
  For any language $L subset.eq Sigma^*$, define the equivalence relation $tilde.op_L$ on $Sigma^*$ by
  $
    x tilde.op_L y quad :<=> quad forall z in Sigma^*, (x z in L <=> y z in L).
  $
  The *index* of $tilde.op_L$ is the cardinality $|Sigma^* slash tilde.op_L|$ of its set of equivalence classes. Two strings $x, y$ are *distinguishable by $L$* if there exists $z in Sigma^*$ separating $x z$ and $y z$ with respect to $L$.
] <tcs-u1-def-nerode>

Observe that $tilde.op_L$ is *right-invariant*: if $x tilde.op_L y$, then for every $a in Sigma$ and $z in Sigma^*$, $(x a) z = x (a z) in L <=> y (a z) = (y a) z in L$, so $x a tilde.op_L y a$.

#theorem("Myhill\u{2013}Nerode theorem")[
  Let $L subset.eq Sigma^*$ be a language. Then:
  + $L$ is regular if and only if $tilde.op_L$ has finite index.
  + If $L$ is regular, the minimum number of states of any DFA recognizing $L$ equals the index $|Sigma^* slash tilde.op_L|$.
  + Up to state-relabeling isomorphism, there is a unique minimal DFA recognizing $L$.
] <tcs-u1-thm-myhill-nerode>

#proof[
  *($=>$ and lower bound).* Suppose $M = (Q, Sigma, delta, q_0, F)$ is any DFA recognizing $L$. Define the map $phi : Sigma^* -> Q$ by $phi(x) := hat(delta)(q_0, x)$. If $phi(x) = phi(y)$, then for every $z in Sigma^*$,
  $
    hat(delta)(q_0, x z) = hat(delta)(phi(x), z) = hat(delta)(phi(y), z) = hat(delta)(q_0, y z),
  $
  so $x z in L <=> y z in L$, i.e., $x tilde.op_L y$. Thus there is a well-defined surjection $q = phi(x) |-> [x]$ from the reachable states onto $Sigma^* slash tilde.op_L$. The reverse assignment need not be well-defined: a unary DFA with two alternating accepting states recognizes $a^*$, so $epsilon$ and $a$ reach different states in the same Nerode class. Hence $|Sigma^* slash tilde.op_L| <= |Q| < infinity$.

  *($<=$ and attainment).* Conversely, assume $Q_L := Sigma^* slash tilde.op_L$ is finite. By right-invariance of $tilde.op_L$, the transition $delta_L([x], a) := [x a]$ is well-defined. Set $q_(0, L) := [epsilon]$ and $F_L := { [x] | x in L }$ (well-defined because $x tilde.op_L y$ with $z = epsilon$ gives $x in L <=> y in L$). By induction on $|w|$, $hat(delta)_L([epsilon], w) = [w]$, so $w in L(M_L) <=> [w] in F_L <=> w in L$. Thus $M_L$ is a DFA for $L$ with exactly $|Sigma^* slash tilde.op_L|$ states.

  *(Uniqueness).* Let $M$ recognize $L$ with $|Q| = |Q_L|$. The surjection from its reachable states to $Q_L$ is now a bijection, and every state is reachable. It sends the start state to $[epsilon]$, sends an accepting state exactly to a class in $F_L$, and sends $delta(phi(x), a) = phi(x a)$ to $[x a] = delta_L([x], a)$. Thus it is an isomorphism.
]

The Myhill--Nerode theorem yields an immediate and exact non-regularity criterion: to prove $L$ is not regular, it suffices to exhibit an infinite *fooling set* $S subset.eq Sigma^*$ of pairwise $L$-distinguishable strings.

#corollary("Pumping lemma for regular languages")[
  If $L subset.eq Sigma^*$ is regular, there exists a *pumping length* $p >= 1$ such that every $s in L$ with $|s| >= p$ can be written as $s = x y z$ satisfying:
  + $|x y| <= p$,
  + $|y| >= 1$, and
  + $x y^i z in L$ for all $i in NN$.
] <tcs-u1-cor-pumping>

#proof[
  Let $M = (Q, Sigma, delta, q_0, F)$ be a DFA recognizing $L$ and set $p := |Q|$. For $s = s_1 dots s_m in L$ with $m >= p$, the prefix states $q_0, q_1, dots, q_p$ (where $q_j = hat(delta)(q_0, s_1 dots s_j)$) consist of $p + 1$ elements of $Q$. By the pigeonhole principle (#part-ref(<dm-c-chapter>, [Part XII, Chapter 1])), there exist $0 <= j < k <= p$ with $q_j = q_k$. Setting $x = s_1 dots s_j$, $y = s_(j+1) dots s_k$, and $z = s_(k+1) dots s_m$ gives $|x y| = k <= p$, $|y| = k - j >= 1$, and $hat(delta)(q_0, x y^i z) = hat(delta)(q_j, z) = hat(delta)(q_0, s) in F$ for every $i >= 0$.
]

#example("Non-regularity of balanced strings and primes")[
  + The language $L_("eq") := { 0^n 1^n | n in NN }$ is not regular: for any $m != n$, the suffix $z = 1^m$ distinguishes $0^m$ from $0^n$, so ${0^n | n in NN}$ is an infinite set of pairwise $tilde.op_(L_("eq"))$-inequivalent strings.
  + The unary prime language $L_("prime") := { 1^p | p "is prime" }$ is not regular: if $p_0$ were its pumping length, pick a prime $q > p_0$ and decompose $1^q = x y z$ with $1 <= |y| <= p_0$; then $1^(q + |y| q) = x y^(q + 1) z in L_("prime")$ has composite length $q(1 + |y|)$, contradiction.
] <tcs-u1-ex-nonregular>

== Context-Free Grammars, Pushdown Automata, and the Chomsky Hierarchy <tcs-u1-sec-cfg>

Regular languages cannot count arbitrarily deep nesting, as $L_("eq") = {0^n 1^n}$ demonstrates. Adding a single unbounded *stack* (last-in, first-out memory)---equivalently, permitting recursive rewriting rules---produces the context-free languages.

#definition("Context-free grammar (CFG)")[
  A *context-free grammar* is a $4$-tuple $G = (V, Sigma, R, S)$ where $V$ is a finite set of *variables* (nonterminals), $Sigma$ is a finite *terminal* alphabet disjoint from $V$, $S in V$ is the *start variable*, and $R subset.eq V times (V union Sigma)^*$ is a finite set of *production rules* written $A -> alpha$. We write $u A v =>_G u alpha v$ whenever $(A -> alpha) in R$, and $=>_G^*$ for the reflexive-transitive closure. The *language generated by $G$* is
  $
    L(G) := { w in Sigma^* | S =>_G^* w }.
  $
  A language is *context-free* if it is generated by some CFG.
] <tcs-u1-def-cfg>

#proposition("Chomsky normal form and polynomial-time membership (CYK)")[
  Every context-free language $L$ not containing $epsilon$ is generated by a CFG in *Chomsky normal form* (CNF), where every rule has the shape $A -> B C$ ($B, C in V$) or $A -> a$ ($a in Sigma$). Given a fixed CNF grammar $G$ and input $w = w_1 dots w_n in Sigma^n$, whether $w in L(G)$ can be decided in $O(n^3)$ time by dynamic programming.
] <tcs-u1-prop-cyk>

#proof[
  We verify the CYK membership algorithm for a CNF grammar $G = (V, Sigma, R, S)$ (conversion to CNF by eliminating $epsilon$-rules, unit rules, and long right-hand sides is standard; see Sipser [2, Theorem 2.9]). If $n = 0$, reject: no rule in this form derives the empty string. Otherwise, for $1 <= i <= j <= n$, define
  $
    T(i, j) := { A in V | A =>_G^* w_i dots w_j }.
  $
  For $i = j$, $T(i, i) = { A in V | (A -> w_i) in R }$. For $i < j$, every derivation $A =>_G^* w_i dots w_j$ in CNF must begin with some binary rule $A -> B C$, splitting $w_i dots w_j$ at some index $k in {i, dots, j - 1}$ with $B =>_G^* w_i dots w_k$ and $C =>_G^* w_(k+1) dots w_j$. Hence
  $
    T(i, j) = { A in V | exists k in {i, dots, j - 1}, exists (A -> B C) in R, B in T(i, k) and C in T(k + 1, j) }.
  $
  For a fixed grammar, filling the $binom(n + 1, 2)$ table entries in order of increasing length $j - i + 1$ takes $O(n^3)$ time, and $w in L(G) <=> S in T(1, n)$.
]

Context-free languages are equivalently the languages recognized by *nondeterministic pushdown automata* (NFAs augmented with an unbounded stack). Unlike finite automata, deterministic and nondeterministic pushdown automata do *not* coincide (for instance, palindromes ${ w w^R | w in {0, 1}^* }$ require nondeterminism to guess the midpoint), and context-free languages are not closed under intersection or complement: ${0^n 1^n 2^n | n in NN}$ is the intersection of two context-free languages (${0^n 1^n 2^m}$ and ${0^m 1^n 2^n}$) yet fails the CFG pumping lemma.

#theorem("Pumping lemma for context-free languages")[
  If $L subset.eq Sigma^*$ is context-free, there exists $p >= 1$ such that every $s in L$ with $|s| >= p$ decomposes as $s = u v x y z$ with $|v x y| <= p$, $|v y| >= 1$, and $u v^i x y^i z in L$ for all $i in NN$. Consequently, ${0^n 1^n 2^n | n in NN}$ is not context-free.
] <tcs-u1-thm-cfg-pumping>

#proof[
  Let $G = (V, Sigma, R, S)$ be a CNF grammar for $L without {epsilon}$ and set $p := 2^(|V|)$. Any binary parse tree of a string $s in L$ of length $|s| >= p$ has height at least $|V| + 1$, so a longest root-to-leaf path visits at least $|V| + 2$ nodes and therefore repeats some variable $A in V$ within its bottom $|V| + 1$ internal nodes. Let the lower and upper occurrences of $A$ on this path yield substrings $x$ and $v x y$, respectively, giving $s = u v x y z$. Since the upper $A$ has height at most $|V| + 1$, its yield satisfies $|v x y| <= 2^(|V|) = p$; since the binary rule at the upper $A$ splits into two nonempty subtrees, $|v y| >= 1$. Substituting the lower $A$-subtree for the upper yields $u x z in L$, and iterating the upper $A$-context $i$ times yields $u v^i x y^i z in L$.

  For $L = {0^n 1^n 2^n | n in NN}$, applying this to $s = 0^p 1^p 2^p$ forces $v x y$ (of length $<= p$) to contain at most two distinct symbols, so pumping $v$ and $y$ breaks the three-way equality.
]

#data-table(
  (
    ([Regular (Type 3)], [DFA / NFA], [Finite states $O(1)$], [$O(n)$], [Closed under $union, inter, overline(dot)$]),
    ([Context-Free (Type 2)], [Nondeterministic PDA], [Single LIFO stack], [$O(n^3)$ (CYK)], [Closed under $union$, not $inter$ or $overline(dot)$]),
    ([Decidable (Recursive)], [Halting Turing machine], [Unbounded tape], [Arbitrary computable], [Closed under $union, inter, overline(dot)$]),
    ([Computably Enumerable (Type 0)], [Turing machine], [Unbounded tape], [Unbounded / may diverge], [Closed under $union, inter$, not $overline(dot)$]),
  ),
  columns: (1.1fr, 1.0fr, 1.0fr, 0.9fr, 1.3fr),
  header: ([*Class*], [*Machine model*], [*Memory*], [*Membership*], [*Boolean closure*]),
)

#key-idea[
  Finite automata capture constant-memory computation: nondeterminism adds succinctness (up to $2^k$ states) but no power, and Myhill--Nerode identifies the exact state complexity of any language with the index of its right-invariant indistinguishability relation $tilde.op_L$. Adding a stack yields context-free languages, still strictly below Part III's Turing machines---motivating quantitative *resource bounds* on general computation in Chapters 2--4.
]

#reference-note[
  Regular languages, subset construction, Kleene's theorem, pumping lemmas, and CFGs follow Sipser [2, Chapters 1--2], Hopcroft--Motwani--Ullman [3, Chapters 2--7], and Barak [1, Chapter 6]. The link to Turing machines and computably enumerable sets connects directly to #part-ref(<ch05>, [Part III, Chapter 2]).
]

== Exercises <tcs-u1-sec-exercises>

#exercise("DFA for binary divisibility by 5 \u{25C6}")[
  Construct a $5$-state DFA over ${0, 1}$ recognizing the binary encodings of integers divisible by $5$, and prove by induction on string length that your transition function tracks the value modulo $5$.
] <tcs-u1-exer-mod5>

#exercise("Exact state complexity of the k-th bit from the end \u{25C6}")[
  Use @tcs-u1-thm-myhill-nerode to prove that every DFA recognizing $L_k = { w in {0, 1}^* | |w| >= k "and the" k"-th symbol from the end is" 1 }$ has at least $2^k$ states.
] <tcs-u1-exer-kth-from-end>

#exercise("Non-regularity of squares")[
  Prove using the Myhill--Nerode relation $tilde.op_L$ that $L_("sq") := { 1^(n^2) | n in NN }$ is not regular.
] <tcs-u1-exer-squares>

#exercise("Regular intersection with context-free languages \u{25C6}")[
  Prove that if $L$ is context-free and $R$ is regular, then $L inter R$ is context-free (hint: run a PDA for $L$ and a DFA for $R$ in parallel via a product state space). Deduce an alternative proof that ${ w in {a, b, c}^* | hash_a(w) = hash_b(w) = hash_c(w) }$ is not context-free.
] <tcs-u1-exer-cfl-reg>

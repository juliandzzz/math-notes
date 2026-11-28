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

= Interactive Proofs, Zero Knowledge, and the PCP Theorem <tcs-u6-chapter>

The class $"NP"$ models a *static, deterministic* mathematical proof: a prover writes down a witness $y$, and a deterministic verifier checks it completely. What happens if we permit *interaction* and *randomness*---letting the verifier interrogate an untrusted prover across multiple rounds---or if we keep the proof static but allow a randomized verifier to inspect only a *constant number* of randomly chosen bits of the proof? These two generalizations produce two of the deepest theorems in Theoretical Computer Science: Shamir's $"IP" = "PSPACE"$ and the PCP Theorem ($"NP" = "PCP"[O(log n), O(1)]$), which completely reshaped the theory of approximation algorithms.

#prerequisites[
  - *Formal Core prerequisites:* $"TQBF"$ and $"PSPACE"$ (Chapter 4), randomized computation and Schwartz--Zippel (Chapter 5), finite fields (Part IV), and spectral expanders (#part-ref(<dm-s-chapter>, [Part XII, Chapter 8])).
]

#reading-guide((
  ([Interactive proofs $"IP"$ and Graph Non-Isomorphism], [Arora--Barak [4, #("\u{00A7}")#("\u{00A7}")8.1--8.2]; Barak [1, Ch. 17]], [Proved in full]),
  ([Sum-check protocol and Shamir's theorem ($"IP" = "PSPACE"$)], [Arora--Barak [4, #("\u{00A7}")8.3]; Sipser [2, #("\u{00A7}")10.4]], [Proved in full]),
  ([Zero-knowledge proofs and simulator paradigm], [Goldreich [6, Ch. 4]; Arora--Barak [4, #("\u{00A7}")9.2]], [Definitions and GI/3-Coloring protocols]),
  ([PCP theorem, Dinur's proof overview, and hardness of approximation], [Arora--Barak [4, Chs. 11 and 22]], [Equivalence and gap reductions proved; Dinur sketched]),
))

== Interactive Proof Systems and Graph Non-Isomorphism <tcs-u6-sec-ip>

#definition("Interactive proof system (IP)")[
  An *interactive proof system* consists of a computationally unbounded *prover* $P$ and a probabilistic polynomial-time *verifier* $V$ exchanging $k(n) = "poly"(n)$ messages on common input $x in {0, 1}^n$; let $chevron.l P, V chevron.r(x) in {0, 1}$ denote $V$'s final decision. A language $L$ belongs to $"IP"$ if there exists a verifier $V$ such that:
  + *(Completeness)* If $x in L$, there exists a prover $P$ with $"Pr"[chevron.l P, V chevron.r(x) = 1] >= 2 / 3$.
  + *(Soundness)* If $x in.not L$, for *every* prover $P^*$ (even computationally unbounded), $"Pr"[chevron.l P^*, V chevron.r(x) = 1] <= 1 / 3$.
] <tcs-u6-def-ip>

If $V$ is deterministic, interaction adds nothing ($P$ can send the entire transcript up front, collapsing to $"NP"$). With *private randomness*, however, $"IP"$ captures problems not known to lie in $"NP"$.

#example("Graph Non-Isomorphism is in IP")[
  Given two $n$-vertex graphs $G_0, G_1$, the verifier picks a random bit $b <--_R {0, 1}$ and a uniform permutation $pi <--_R S_n$, sends $H := pi(G_b)$ to $P$, and accepts iff $P$ replies with $b' = b$.
  + If $G_0 cancel(tilde.equiv) G_1$, the unbounded prover identifies which graph is isomorphic to $H$ and answers $b' = b$ with probability $1$.
  + If $G_0 tilde.equiv G_1$, the distribution of $pi(G_0)$ is identical to that of $pi(G_1)$, so $H$ conveys zero information about $b$, and *no* prover can guess $b$ with probability exceeding $1 / 2$. Repeating twice independently lowers soundness error to $1 / 4$.
] <tcs-u6-ex-gni>

In a *public-coin* protocol, each verifier message reveals a fresh independent block of random coins as it is drawn; future coins are not revealed in advance. The *Arthur--Merlin* classes $"MA"$ and $"AM"$ are the constant-round variants with Merlin speaking before Arthur's randomized test, or Arthur sending the public coins before Merlin's reply, respectively. Goldwasser and Sipser proved that every private-coin $"IP"$ protocol can be simulated by a public-coin protocol with only a $2$-round overhead.

== The Sum-Check Protocol and IP = PSPACE <tcs-u6-sec-ip-pspace>

How large is $"IP"$? First, $"IP" subset.eq "PSPACE"$. Fix the input $x$ and pad the verifier to use an $R = "poly"(n)$-bit random tape. Recurse on *public transcripts*, not on individual hidden tapes. At a terminal transcript, enumerate the tapes consistent with the observed verifier messages and count those on which $V$ accepts. At a verifier node, sum the counts over its possible next messages, which partition the consistent tapes. At a prover node, take the maximum over next messages: the prover must choose one message for all tapes compatible with what it sees. Dividing the resulting count by $2^R$ gives the optimal acceptance probability. The recursion has polynomial depth and needs only polynomial space to store transcripts, enumerate tapes and messages, and keep counts. Lund, Fortnow, Karloff, and Nisan (1990) and Adi Shamir (1990) proved the stunning converse via *arithmetization* over finite fields.

#theorem("Sum-Check protocol (LFKN)")[
  Let $FF$ be a finite field, let $g in FF[x_1, dots, x_m]$ be an $m$-variate polynomial of individual degree at most $d$ in each variable, and suppose $V$ has oracle access to evaluate $g$ at any point of $FF^m$. Given a claimed sum $K in FF$, there is an $m$-round public-coin interactive protocol for checking
  $
    K = sum_(b_1 in {0, 1}) sum_(b_2 in {0, 1}) dots sum_(b_m in {0, 1}) g(b_1, dots, b_m)
  $
  with completeness $1$, soundness error at most $m d / |FF|$, and $O(m (d + 1))$ verifier field operations plus a single evaluation of $g$. In a standard finite-field representation, elements use $O(log |FF|)$ bits and field operations take time polynomial in $log |FF|$. The same protocol with challenges sampled uniformly from a nonempty $S subset.eq FF$ has soundness error at most $m d / |S|$; choosing $|S|$ to be a power of two gives exact uniform draws with a fixed number of fair bits.
] <tcs-u6-thm-sumcheck>

#proof[
  In round $i = 1, dots, m$ (having already fixed random field elements $r_1, dots, r_(i - 1) in FF$ and holding a claimed sub-sum $K_(i - 1)$, with $K_0 := K$):
  + $P$ sends a univariate polynomial $s_i(X) in FF[X]$ of degree at most $d$, purportedly equal to
    $
      g_i(X) := sum_(b_(i + 1), dots, b_m in {0, 1}) g(r_1, dots, r_(i - 1), X, b_(i + 1), dots, b_m).
    $
  + $V$ checks $deg(s_i) <= d$ and $s_i(0) + s_i(1) = K_(i - 1)$ (rejecting if false).
  + $V$ draws $r_i <--_R FF$, sends $r_i$ to $P$, and updates $K_i := s_i(r_i)$.
  After round $m$, $V$ queries the true value $g(r_1, dots, r_m)$ and accepts iff $K_m = g(r_1, dots, r_m)$.

  *(Completeness).* If $K$ is the true sum and $P$ sends $s_i = g_i$ in every round, then $g_i(0) + g_i(1) = K_(i - 1)$ (the original sum for $i = 1$, and $g_(i - 1)(r_(i - 1))$ thereafter) and $K_m = g_m(r_m) = g(r_1, dots, r_m)$, so $V$ accepts with probability $1$.

  *(Soundness).* Suppose $K != sum_(b in {0, 1}^m) g(b)$. We prove by induction on $m$ that any prover $P^*$ succeeds with probability at most $m d / |FF|$. In round $1$, because $g_1(0) + g_1(1) != K = s_1(0) + s_1(1)$, we must have $s_1 != g_1$ as polynomials. Since both have degree at most $d$, they agree on at most $d$ points of $FF$, or of the challenge set $S$, so for challenges from the full field $"Pr"_(r_1)[s_1(r_1) = g_1(r_1)] <= d / |FF|$. Conditioned on $s_1(r_1) != g_1(r_1)$, the remaining $m - 1$ rounds test a false sum claim $K_1 != g_1(r_1)$ on an $(m - 1)$-variate polynomial, so by the induction hypothesis $P^*$ succeeds with probability at most $(m - 1) d / |FF|$. By union bound, total acceptance probability is at most $d / |FF| + (m - 1) d / |FF| = m d / |FF|$.
]

#theorem("Shamir's theorem (IP = PSPACE)")[
  $"IP" = "PSPACE"$.
] <tcs-u6-thm-ip-pspace>

#proof[
  Having already established $"IP" subset.eq "PSPACE"$, it suffices by @tcs-u4-thm-tqbf to place $"TQBF" in "IP"$. Given a TQBF $Psi = Q_1 x_1 dots Q_m x_m phi(x_1, dots, x_m)$ of size $n$, take a prime $p > 12 (m + 1)^2 (n + 1)$ of polynomial magnitude (found by trial division in polynomial time). Arithmetize $phi$ over $FF_p$ by replacing $not z |-> 1 - z$, $y and z |-> y z$, and $y or z |-> 1 - (1 - y)(1 - z)$, yielding an arithmetic formula $P_phi$ of degree $<= n$ agreeing with $phi$ on Boolean inputs.

  For $forall x_i$ use $(Pi_(x_i) f) := f|_(x_i = 0) dot.c f|_(x_i = 1)$. For $exists x_i$ use $(E_(x_i) f) := 1 - (1 - f|_(x_i = 0))(1 - f|_(x_i = 1))$. These are Boolean AND and OR on Boolean inputs. In particular their composition equals $1$ for true formulas and $0$ for false ones; simply summing for $exists$ does not preserve this property in a finite field. Each quantifier can double the degree of every remaining variable.

  Shamir's key insight is the *degree-reduction (linearization) operator* $L_(x_j)$:
  $
    (L_(x_j) f)(x_1, dots, x_m) := (1 - x_j) f(x_1, dots, 0, dots, x_m) + x_j f(x_1, dots, 1, dots, x_m).
  $
  On Boolean inputs $L_(x_j) f = f$, and $L_(x_j) f$ has individual degree at most $1$ in $x_j$ without increasing other individual degrees. After each quantifier $Q_i$ in the inside-out evaluation, linearize in every remaining variable $x_1, dots, x_(i - 1)$. This preserves the Boolean value while bounding the intermediate individual degrees by $2 n$: the first quantifier acts on $P_phi$ of degree at most $n$, and subsequent ones act on polynomials of individual degree at most $1$. There are at most $m (m + 1) / 2$ quantifier and linearization operators.

  The verifier starts with the claim that the final value is $1$ and strips the operators in reverse order of evaluation. In a round, the current claim is $K$ at a fixed assignment of the remaining variables. The prover sends a degree-$<= 2 n$ polynomial $s(X)$ purporting to give the value of the immediate predecessor with all coordinates fixed except the operator's variable. The verifier checks $1 - (1 - s(0))(1 - s(1)) = K$ for $E$, $s(0) s(1) = K$ for $Pi$, or $(1 - r_j) s(0) + r_j s(1) = K$ for $L_(x_j)$, where $r_j$ is the current $x_j$ coordinate. It then sets this coordinate to a fresh public challenge $r$ and updates the claim to $s(r)$. At the end it evaluates $P_phi$ directly at the recorded point. True claims pass with the honest prover. For a false claim, a passing $s$ differs from the true predecessor polynomial, so the chance that the new claim becomes true is at most $2 n / |S|$, with challenges taken from a power-of-two subset $S subset.eq FF_p$ of size $|S| > p / 2$. The union bound over the rounds gives soundness error less than $2 n m (m + 1) / p < 1 / 3$.
]

== Zero-Knowledge Proofs <tcs-u6-sec-zk>

Can a prover convince a verifier that a statement $x in L$ is true while revealing *zero additional information* beyond the single bit "$x in L$"? Formalizing "zero additional information" requires the *simulation paradigm*: anything the verifier observes in the interaction could have been generated efficiently by the verifier *alone*, without ever talking to the prover.

#definition("Zero-knowledge interactive proof")[
  An interactive proof $(P, V)$ for $L$ is *perfect (resp. computational) zero-knowledge* if for every probabilistic polynomial-time verifier $V^*$ (even malicious), there exists an *expected* probabilistic polynomial-time simulator $S$ such that for all $x in L$, the view distribution $"View"_(V^*)(chevron.l P, V^* chevron.r(x))$ (including the verifier's random tape) is identical to (resp. computationally indistinguishable from, @tcs-u8-def-indist) the output distribution $S(x)$.
] <tcs-u6-def-zk>

#example("Zero-knowledge proofs for Graph Isomorphism and all of NP")[
  + *(Graph Isomorphism --- Perfect ZK).* Suppose $P$ knows an isomorphism $sigma : G_0 -> G_1$. $P$ sends a random isomorphic copy $H := pi(G_0)$ ($pi <--_R S_n$); $V$ sends a random challenge bit $b <--_R {0, 1}$; $P$ sends $tau := pi$ if $b = 0$ and $tau := pi compose sigma^(-1)$ if $b = 1$. The verifier checks that $tau$ is a permutation and $tau(G_b) = H$. A simulator samples $V^*$'s tape once and rewinds with that same tape: each trial guesses $hat(b) <--_R {0, 1}$, sends $H = pi(G_(hat(b)))$ using a fresh $pi$, and keeps the trial only if the challenge equals $hat(b)$, in which case it responds with $pi$. For an invalid challenge or an abort, use the same abort behavior as the real interaction and keep the trial only when $hat(b) = 0$. On isomorphic inputs $H$ is independent of the guess, so the probability of keeping a trial is exactly $1 / 2$ even conditioned on the tape and $H$. Also, the kept response is uniform among the isomorphisms from $G_b$ to $H$, as in the real view. This gives perfect simulation in an expected $2$ trials.
  + *(3-Coloring --- Computational ZK for all of $"NP"$).* Using computationally hiding, statistically binding commitments such as Naor's (@tcs-u8-sec-crypto-primitives), $P$ randomly permutes the colors of a valid $3$-coloring and commits to every vertex color. $V$ samples an edge and checks that the openings at its two endpoints give distinct valid colors. Conditional on binding, any fixed commitments on a no-instance fail on at least one edge, so polynomially many sequential repetitions with fresh verifier coins reduce soundness error; statistical binding failure adds only a negligible error. For simulation, guess the queried edge, commit to a uniform distinct color pair there and dummy colors elsewhere, and rewind on a wrong guess. A hybrid replacing the unopened commitments by real ones shows computational indistinguishability for polynomially many trials: under real commitments the guess succeeds with probability inverse in the number of edges, so one can cap trials with negligible simulation failure in that comparison. Sequential simulation and the $"NP"$-completeness of $"3-COLOR"$ (@tcs-u3-thm-karp-graph) yield the result: *assuming one-way functions exist, every language in $"NP"$ has a computational zero-knowledge proof* (Goldreich--Micali--Wigderson, with commitments obtained from a PRG).
] <tcs-u6-ex-zk>

== The PCP Theorem and Hardness of Approximation <tcs-u6-sec-pcp>

Now return from interactive proofs to static proofs $pi in {0, 1}^*$---but let the verifier toss $r(n)$ random coins and read only $q(n)$ bits of $pi$ at positions computed from $x$, the coins, and possibly previous replies.

#definition("Probabilistically Checkable Proofs (PCP)")[
  A language $L$ belongs to $"PCP"[r(n), q(n)]$ if there is a polynomial-time randomized verifier $V$ that, on input $x$ of length $n$ and oracle access to a proof string $pi$, uses $O(r(n))$ random bits, queries at most $O(q(n))$ bits of $pi$, and satisfies:
  + *(Completeness)* If $x in L$, there exists $pi$ with $"Pr"[V^pi(x) = 1] = 1$.
  + *(Soundness)* If $x in.not L$, for *every* $pi$, $"Pr"[V^pi(x) = 1] <= 1 / 2$.
] <tcs-u6-def-pcp>

#theorem("The PCP Theorem (AS / ALMSS 1992; Dinur 2005)")[
  $"NP" = "PCP"[O(log n), O(1)]$.
] <tcs-u6-thm-pcp>

Equivalently, there exists a constant $epsilon_0 > 0$ such that distinguishing *satisfiable* $3$-CNF formulas from $3$-CNF formulas in which *at most a $(1 - epsilon_0)$ fraction of clauses* can be simultaneously satisfied ($"Gap-3SAT"_(1, 1 - epsilon_0)$) is $"NP"$-hard!

#proposition("Equivalence of PCP and Gap-CSP hardness")[
  $"NP" subset.eq "PCP"[O(log n), O(1)]$ holds if and only if there exist constants $q >= 2$ and $epsilon_0 > 0$ such that deciding whether a $q$-CSP (constraint satisfaction problem with $q$-ary constraints) has maximum satisfiable fraction $1$ versus $<= 1 - epsilon_0$ is $"NP"$-hard.
] <tcs-u6-prop-pcp-gap>

#proof[
  *($=>$)* Fix an $"NP"$ language $L$ with such a PCP verifier and let $q_0$ be its constant query bound. For a fixed random string $r$, enumerate its binary query decision tree of depth at most $q_0$. At most $2^(q_0) - 1$ distinct proof positions occur, including all branches of an adaptive verifier. Use one shared variable per proof position and one constant-arity constraint $C_r$ requiring that the decision tree accept on the given assignment. There are only polynomially many random strings, so both the number of variables and the number of constraints are polynomial. Completeness $1$ gives a fully satisfiable instance when $x in L$; soundness $1 / 2$ means at most half the constraints are satisfiable when $x in.not L$.
  *($<=$)* Given a reduction from $L$ to a $(1, 1 - epsilon_0)$-gap $q$-CSP with $m = "poly"(n)$ constraints, use a variable assignment as the PCP proof. If $m = 0$, accept. Otherwise pad the indexed constraint list with duplicates to size $m' = 2^ceil(log_2 m) < 2 m$. A no-instance still violates at least $epsilon_0 m$ of the $m'$ constraints. Sample an index with $ceil(log_2 m)$ fair bits, then read its $q = O(1)$ variables. Repeating independently $ceil(2 / epsilon_0)$ times and accepting only if every check passes keeps perfect completeness and reduces soundness error below $1 / 2$.
]

#proof-sketch[
  *(Dinur's combinatorial proof of the PCP Theorem).*
  Starting from a $2$-CSP (over alphabet size $Sigma_0$) with trivial soundness gap $1 / m$, Dinur iterates $O(log m)$ rounds of *gap amplification*---each round doubling the unsatisfiability gap $epsilon |-> min(2 epsilon, epsilon_0)$ while blowing up the instance size only by a constant factor:
  + *Preprocessing (degree & expansion):* Replace high-degree vertices by expander graphs (Part XII, Chapter 8) and add self-loops/superimposed expanders so the constraint graph is $d$-regular with constant spectral expansion.
  + *Powering (random walks):* Replace each constraint by a $t$-step random walk on the expander; each vertex now holds a local view of its radius-$t$ ball (alphabet grows to $Sigma_0^(d^t)$), amplifying the fraction of violated edges by $Omega(t)$ (the core combinatorial lemma).
  + *Alphabet reduction (composition):* Compose each bloated constraint with a constant-size *assignment tester* (Hadamard / long-code PCP) to shrink the alphabet back to $Sigma_0$ while losing only a fixed constant factor in the gap.
  After $O(log m)$ rounds, the gap reaches a constant $epsilon_0 > 0$ while instance size remains $m dot.c C^(O(log m)) = "poly"(m)$. See Arora--Barak [4, Chapter 22].
]

#corollary("Optimal inapproximability of MAX-3SAT (H\u{00E5}stad) and MAX-CLIQUE")[
  + By @tcs-u6-thm-pcp, $"MAX-3SAT"$ has no PTAS unless $"P" = "NP"$. Moreover, H#("\u{00E5}")stad's $3$-bit PCP theorem (using Boolean Fourier analysis, Extended Note 1 @p16-note-boolean-fourier) proves that for every $delta > 0$, achieving a $(7 / 8 + delta)$-approximation is $"NP"$-hard even when every clause has exactly three distinct variables. On these instances a uniformly random assignment satisfies exactly a $7 / 8$ fraction of clauses in expectation.
  + By graph-product amplification of PCP (and H#("\u{00E5}")stad / Zuckerman), approximating $"MAX-CLIQUE"$ within $n^(1 - delta)$ is $"NP"$-hard for every $delta > 0$.
] <tcs-u6-cor-inapprox>

#key-idea[
  Adding interaction and randomness turns polynomial-time proof verification from $"NP"$ all the way into $"PSPACE"$ via arithmetization and the sum-check protocol ($"IP" = "PSPACE"$). Restricting to $O(log n)$ random coins and $O(1)$ static proof queries recovers $"NP"$ exactly ($"NP" = "PCP"[O(log n), O(1)]$), revealing that $"NP"$-hardness survives constant-factor approximation gaps.
]

#reference-note[
  $"IP"$, sum-check, Shamir's theorem, zero-knowledge, PCP, Dinur's proof, and H#("\u{00E5}")stad's inapproximability follow Arora--Barak [4, Chapters 8, 9, 11, and 22], Barak [1, Chapter 17], and Goldreich [6, Chapter 4].
]

== Exercises <tcs-u6-sec-exercises>

#exercise("Soundness amplification of IP \u{25C6}")[
  Prove that repeating an $"IP"$ protocol $k = "poly"(n)$ times in sequence and taking the majority vote reduces completeness and soundness errors from $1 / 3$ to $2^(-Omega(k))$.
] <tcs-u6-exer-ip-amp>

#exercise("Sum-check for #SAT \u{25C6}")[
  Show directly using @tcs-u6-thm-sumcheck (without needing linearization) that deciding whether a $3$-CNF formula $phi$ has *exactly* $K$ satisfying assignments lies in $"IP"$ (in fact, $"#SAT"$ has an interactive proof).
] <tcs-u6-exer-sharpsat-ip>

#exercise("Inapproximability of Vertex Cover from Gap-3SAT \u{25C6}")[
  Assuming $"Gap-3SAT"_(1, 1 - epsilon_0)$ is $"NP"$-hard, use the reduction of @tcs-u3-thm-karp-graph ($"3SAT" <=_p "INDSET" <=_p "VERTEX-COVER"$) to show there exists a constant $delta > 0$ such that approximating Minimum Vertex Cover within factor $1 + delta$ is $"NP"$-hard.
] <tcs-u6-exer-vc-inapprox>

#exercise("Cost of guess-and-rewind for parallel Graph Isomorphism")[
  In the $n$-fold parallel repetition of @tcs-u6-ex-zk, suppose the simulator guesses a uniform challenge vector in ${0, 1}^n$ and keeps only trials that match the verifier's challenge. For isomorphic inputs and a verifier that always sends a valid vector, compute the probability of a match and the expected number of trials. Why does this not rule out efficient simulation for a verifier that always sends the same known vector?
] <tcs-u6-exer-zk-rewind>

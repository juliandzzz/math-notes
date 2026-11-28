#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Circuit Lower Bounds, Complexity Barriers, and Algebraic/Proof Complexity <p16-note-barriers-lower-bounds>

Why has $"P"$ versus $"NP"$ resisted fifty years of attack despite the arsenal of tools in Chapters 2--6? Complexity theory has turned its lens inward to *prove theorems about proofs*: three formal *barriers*---Relativization, Natural Proofs, and Algebrization---limit which relativizing, natural, and algebrizing arguments can resolve $"P"$ vs. $"NP"$. Alongside these barriers, unconditional lower bounds succeed spectacularly in restricted settings: constant-depth circuits ($"AC"^0$, $"AC"^0[p]$), algebraic circuits ($"VP"$ vs. $"VNP"$), and propositional proof systems (Resolution).

== Three Complexity Barriers: Relativization, Natural Proofs, and Algebrization <p16-bl-sec-barriers>

An argument *relativizes* if it holds verbatim when every Turing machine is granted access to an arbitrary oracle $O subset.eq {0, 1}^*$. For example, the Time Hierarchy Theorem (@tcs-u3-thm-time-hierarchy) relativizes in the usual oracle-time model. The configuration-graph proof of Savitch's Theorem (@tcs-u4-thm-savitch) likewise applies when the oracle query tape counts toward the space bound.

#theorem("Baker\u{2013}Gill\u{2013}Solovay theorem (Relativization barrier)")[
  There exist oracles $A, B subset.eq {0, 1}^*$ such that
  $
    "P"^A = "NP"^A quad "and" quad "P"^B != "NP"^B.
  $
  Consequently, no relativizing proof technique can resolve $"P"$ versus $"NP"$.
] <p16-bl-thm-bgs>

#proof[
  *(Oracle $A$).* Take $A := "TQBF"$. Every polynomial-time nondeterministic oracle machine makes only polynomial-length queries; on any branch, each answer can be computed in polynomial space and the space reused. Thus $"NP"^A subset.eq "NPSPACE" = "PSPACE"$ by Savitch. Since every $"PSPACE"$ language reduces to $A$ in polynomial time, $"PSPACE" subset.eq "P"^A$, and the two oracle-time classes coincide.

  *(Oracle $B$).* For any oracle $B$, define the unary test language $U_B := { 1^n | exists x in {0, 1}^n, x in B }$. Clearly $U_B in "NP"^B$ (nondeterministically guess $x in {0, 1}^n$ and query $x in B$). We construct $B$ in stages $i = 1, 2, dots$ to diagonalize against an enumeration $(M_i)_(i >= 1)$ of all deterministic polynomial-time oracle Turing machines (with $M_i$ clocked at $n^i$ steps, scheduling all machines with arbitrarily large clock exponents). Maintain an integer $n_i$ strictly larger than every string length queried or decided in earlier stages, and large enough that $n_i^i < 2^(n_i)$. Simulate $M_i^B(1^(n_i))$ using the already-fixed part of $B$, answering "no" to any query of length $>= n_i$ and recording all queried strings:
  + If $M_i^B(1^(n_i))$ accepts, place *no* strings of length $n_i$ into $B$ (so $1^(n_i) in.not U_B$).
  + If $M_i^B(1^(n_i))$ rejects, since $M_i$ made at most $n_i^i < 2^(n_i)$ queries, pick some *unqueried* string $x^* in {0, 1}^(n_i)$ and add $x^*$ to $B$ (so $1^(n_i) in U_B$ without altering $M_i^B(1^(n_i))$!).
  Set $n_(i + 1) > max(n_i^i, n_i)$ so later stages never disturb $M_i$'s computation. Thus no $M_i^B$ decides $U_B$, giving $U_B in "NP"^B without "P"^B$.
]

Two further barriers rule out non-relativizing methods:
- *Natural Proofs Barrier (Razborov--Rudich 1997):* Suppose a combinatorial property $cal(C)_n$ of Boolean functions $f : {0, 1}^n -> {0, 1}$ proves a circuit lower bound $f in.not "P/poly"$ and is both *large* (holds for a fraction $>= 2^(-O(n))$ of all Boolean functions) and *constructive* (testable in $"poly"(2^n)$ time from the truth table of $f$). Then $cal(C)_n$ immediately distinguishes *pseudorandom functions* (which lie in $"P/poly"$, hence fail $cal(C)_n$) from truly random functions (which pass $cal(C)_n$)! Thus, *assuming exponentially strong one-way functions exist, no "natural" proof can prove $"NP" cancel(subset.eq) "P/poly"$*.
- *Algebrization Barrier (Aaronson--Wigderson 2009):* Even though arithmetization (@tcs-u6-thm-ip-pspace, $"IP" = "PSPACE"$) is *non-relativizing*, it *algebrizes* (holds relative to low-degree polynomial extensions $tilde(O)$ of any oracle $O$). Aaronson and Wigderson showed that separating $"P"$ from $"NP"$ requires non-algebrizing techniques as well.

== Unconditional Lower Bounds for Constant-Depth Circuits <p16-bl-sec-ac0>

Inside bounded-depth circuit classes (@tcs-u2-def-nc-ac), combinatorics and polynomial approximation yield celebrated unconditional separations.

#theorem("Furst\u{2013}Saxe\u{2013}Sipser / Ajtai / H\u{00E5}stad (PARITY not in AC^0)")[
  For each fixed $d >= 2$, every depth-$d$ unbounded-fan-in circuit over ${"AND", "OR", "NOT"}$ computing $"PARITY"_n(x) = x_1 xor dots xor x_n$ requires size $2^(Omega(n^(1 / (d - 1))))$. In particular, $"PARITY" in.not "AC"^0$.
] <p16-bl-thm-hastad>

#proof-sketch[
  *H#("\u{00E5}")stad's Switching Lemma* states that if $F$ is a $k$-DNF and a random restriction leaves each variable free independently with probability $p$ (and otherwise fixes it to a random bit), the probability that $F$ restricted has decision-tree depth at least $s$ is at most $(5 p k)^s$. The dual statement holds for CNFs. To apply this, put negations at the input and alternate AND and OR layers. First leave half the variables free; by a union bound the bottom gates of width greater than $w = ceil(C log(S + n))$ become constant with high probability, where $S$ is circuit size and $C$ is a sufficiently large constant. On each of the next $d - 2$ restrictions use $p = c / w$ with small constant $c$: the switching lemma with $s = w$ and a union bound let the width-$w$ bottom two levels switch and merge into the next layer. Use one last such restriction on the resulting width-$w$ CNF or DNF and apply the lemma with $s = 1$ to make it constant with probability at least $9 / 10$. If $log S$ is at most a sufficiently small constant times $n^(1 / (d - 1))$, the expected number of surviving variables after all restrictions is $(n / 2) (c / w)^(d - 1)$, large enough that at least one survives with probability at least $9 / 10$. Parity on a nonempty set is nonconstant, a contradiction. See Arora--Barak [4, Theorem 14.1].
]

What if we add unbounded-fan-in $"MOD"_2$ (parity) gates to $"AC"^0$, forming $"AC"^0[2]$? Razborov and Smolensky proved that $"MOD"_3 in.not "AC"^0[2]$ (and more generally $"MOD"_q in.not "AC"^0[p]$ for distinct primes $p, q$) via the *polynomial approximation method*: every gate in $"AC"^0[p]$ of size $S$ and depth $d$ is approximated on $1 - epsilon$ of inputs by a polynomial over $FF_p$ of degree $O((log(S / epsilon))^d)$, whereas $"MOD"_q$ cannot be approximated to arbitrarily small constant error under the uniform distribution by polynomials of degree $o(sqrt(n))$ over $FF_p$ (a direct application of the polynomial method from #part-ref(<p12-note-additive-comb>, [Part XII, Extended Note 2])).

== Algebraic Complexity (VP vs. VNP) and Proof Complexity <p16-bl-sec-alg-proof>

- *Algebraic Complexity ($"VP"$ vs. $"VNP"$):* Leslie Valiant formulated the algebraic analogue of $"P"$ vs. $"NP"$ for polynomial families $(f_n)$ over a field $FF$: $"VP"$ consists of polynomial families with polynomially many variables and degree $"poly"(n)$ computable by polynomial-size arithmetic circuits ($+, times$ gates), while $"VNP"$ consists of exponential Boolean sums $f_n(x) = sum_(e in {0, 1}^("poly"(n))) g_n(x, e)$ with $(g_n) in "VP"$. The *determinant* $"det"_n$ lies in $"VP"$ (and is complete for algebraic branching programs), whereas the *permanent* $"perm"_n$ is $"VNP"$-complete (over $"char"(FF) != 2$)! The analogy motivates geometric complexity theory over $CC$; the algebraic separation is a separate open problem, not a known prerequisite for separating $"P"$ from $"NP"$.
- *Propositional Proof Complexity:* Cook and Reckhow observed that $"NP" = "coNP"$ *if and only if* there exists a *polynomially bounded propositional proof system* in which every unsatisfiable CNF formula $phi$ admits a proof of length $"poly"(|phi|)$. In *Resolution* (deriving $C or D$ from $C or x$ and $D or not x$ until reaching the empty clause), Ben-Sasson and Wigderson proved a sharp *size--width tradeoff*: every Resolution refutation of a $k$-CNF on $n$ variables of size $S$ implies a refutation of clause width $w <= O(sqrt(n log S)) + k$. Separately, Haken (1985) proved that the standard *Pigeonhole Principle* $"PHP"_n^(n + 1)$ (no injection from $n + 1$ pigeons to $n$ holes) requires Resolution refutation size $2^(Omega(n))$. The displayed width bound alone does not give that estimate: the standard formula already has width $n$ and $n (n + 1)$ variables.

#reference-note[
  Baker--Gill--Solovay, Natural Proofs, Algebrization, H#("\u{00E5}")stad's Switching Lemma, Razborov--Smolensky, $"VP"$/$"VNP"$, and Resolution follow Arora--Barak [4, Chapters 3, 14, 16, 23] and Jukna, *Boolean Function Complexity* [14].
]

== Exercises <p16-bl-sec-exercises>

#exercise("Non-relativization of IP = PSPACE")[
  Explain why the proof of @tcs-u6-thm-ip-pspace ($"IP" = "PSPACE"$) fails to relativize: specifically, what goes wrong when attempting to arithmetize an arbitrary black-box oracle $O$ inside the sum-check protocol? (Indeed, Fortnow--Sipser constructed an oracle $O$ with $"coNP"^O cancel(subset.eq) "IP"^O$.)
] <p16-bl-exer-ip-nonrel>

#exercise("Pigeonhole formulas and Resolution width")[
  Encode the Pigeonhole Principle $"PHP"_n^(n + 1)$ as an unsatisfiable CNF of size $O(n^3)$, measured in literal occurrences. Show that deleting one pigeon's at-least-one-hole clause leaves a satisfiable formula and that any satisfying assignment sends the other $n$ pigeons injectively to the $n$ holes. Compute the initial clause width and the number of variables, and explain why an $Omega(n)$ width lower bound alone does not imply an exponential size lower bound by the stated size--width tradeoff.
] <p16-bl-exer-php>

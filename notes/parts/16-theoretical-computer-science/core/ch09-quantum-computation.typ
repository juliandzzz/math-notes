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

= Quantum Computation <tcs-u9-chapter>

The Extended Church--Turing Thesis posits that any physically realizable computing device can be simulated by a probabilistic Turing machine with at most polynomial overhead. Quantum mechanics challenges this thesis: replacing probabilities in $ell_1$ by complex *probability amplitudes* in $ell_2$ allows interference, enabling Shor's polynomial-time factoring algorithm and Grover's quadratic search speedup. Quantum polynomial time is contained in $"PSPACE"$; whether the containment is strict is unknown.

#prerequisites[
  - *Formal Core prerequisites:* Inner-product spaces, unitary operators, and times.o products (Part IV, Chapters 3 and 5), Boolean circuits (Chapter 2), $"PSPACE"$ (Chapter 4), and modular arithmetic / number theory (Part X).
]

#reading-guide((
  ([Qubits, unitary circuits, measurement, No-Cloning], [Nielsen--Chuang [7, Chs. 1--2]; Barak [1, Ch. 20]], [Proved in full]),
  ([$"BQP"$ and $"BQP" subset.eq "PSPACE"$], [Arora--Barak [4, #("\u{00A7}")10.2]; Bernstein--Vazirani (1997)], [Proved in full]),
  ([Deutsch--Jozsa and Simon's exponential speedup], [Nielsen--Chuang [7, #("\u{00A7}")1.4]; Arora--Barak [4, #("\u{00A7}")10.4]], [Proved in full]),
  ([QFT and Shor's period-finding / factoring algorithm], [Nielsen--Chuang [7, Ch. 5]; Arora--Barak [4, #("\u{00A7}")10.6]], [Quantum circuit & analysis proved]),
  ([Grover's search and BBBV $Omega(sqrt(N))$ lower bound], [Nielsen--Chuang [7, Ch. 6]; Bennett et al. (1997)], [Both upper and lower bounds proved in full]),
))

== Quantum States, Unitary Gates, and the No-Cloning Theorem <tcs-u9-sec-postulates>

#definition("Quantum state, unitary evolution, and measurement")[
  An *$n$-qubit pure quantum state* is a unit vector $|psi chevron.r = sum_(x in {0, 1}^n) alpha_x |x chevron.r in (CC^2)^(times.o n) tilde.equiv CC^(2^n)$, where ${|x chevron.r | x in {0, 1}^n}$ is the orthonormal *computational basis* and $sum_(x in {0, 1}^n) |alpha_x|^2 = 1$.
  + *(Unitary evolution)* A *quantum gate* on $k$ qubits is a unitary matrix $U in U(2^k)$ ($U^dagger U = I$). To apply it to any ordered set of $k$ target qubits, let $P$ permute those tensor factors to the first $k$ positions in the given order; the full action is $P^dagger (U times.o I_(2^(n - k))) P$.
  + *(Measurement)* Measuring $|psi chevron.r$ in the computational basis yields classical outcome $x in {0, 1}^n$ with probability $|alpha_x|^2$ (*Born's rule*) and collapses the post-measurement state to $|x chevron.r$.
] <tcs-u9-def-quantum-state>

Standard single- and two-qubit gates include the *Hadamard* gate $H := frac(1, sqrt(2)) mat(1, 1; 1, -1)$, the Pauli gates $X = mat(0, 1; 1, 0)$ and $Z = mat(1, 0; 0, -1)$, the $T$-gate $T = "diag"(1, e^(i pi / 4))$, and the two-qubit controlled-NOT gate $"CNOT" |a, b chevron.r = |a, a xor b chevron.r$. Note that $H^(times.o n) |x chevron.r = 2^(-n / 2) sum_(y in {0, 1}^n) (-1)^(chevron.l x, y chevron.r) |y chevron.r$ is precisely the Fourier--Walsh transform on $FF_2^n$. A state that cannot be factored as $|phi_1 chevron.r times.o |phi_2 chevron.r$---such as the *Bell state* $(|00 chevron.r + |11 chevron.r) / sqrt(2) = "CNOT" (H times.o I) |00 chevron.r$---is *entangled*.

Unlike classical bits, an unknown quantum state cannot be duplicated.

#theorem("No-Cloning Theorem (Wootters\u{2013}Zurek / Dieks)")[
  There exists no unitary operator $U$ on $cal(H) times.o cal(H)$ (with $dim cal(H) >= 2$) and fixed ancilla $|0 chevron.r in cal(H)$ such that $U(|psi chevron.r times.o |0 chevron.r) = |psi chevron.r times.o |psi chevron.r$ for all unit vectors $|psi chevron.r in cal(H)$.
] <tcs-u9-thm-no-cloning>

#proof[
  Suppose such a unitary $U$ existed. For any two unit states $|psi chevron.r, |phi chevron.r in cal(H)$, unitarity preserves inner products:
  $
    chevron.l psi | phi chevron.r = (chevron.l psi | times.o chevron.l 0 |)(|phi chevron.r times.o |0 chevron.r) = (chevron.l psi | times.o chevron.l psi |)(|phi chevron.r times.o |phi chevron.r) = chevron.l psi | phi chevron.r^2.
  $
  Thus $chevron.l psi | phi chevron.r in {0, 1}$, contradicting the choice $|psi chevron.r = |0 chevron.r$ and $|phi chevron.r = (|0 chevron.r + |1 chevron.r) / sqrt(2)$ where $chevron.l psi | phi chevron.r = 1 / sqrt(2)$.
]

== BQP and BQP subset.eq PSPACE <tcs-u9-sec-bqp>

A *quantum circuit* is a sequence of $T$ elementary gates from a universal finite gate set such as ${H, T, "CNOT"}$ (by the *Solovay--Kitaev theorem*, any single-qubit unitary is approximated to accuracy $epsilon$ using $O(log^c(1 / epsilon))$ gates from this discrete basis).

#definition("Bounded-error Quantum Polynomial Time (BQP)")[
  A language $L subset.eq {0, 1}^*$ belongs to $"BQP"$ if there is a polynomial-time uniform family of quantum circuits $(Q_n)$ over ${H, T, "CNOT"}$ (using $m(n) = "poly"(n)$ qubits and $T(n) = "poly"(n)$ gates) such that on every input $x in {0, 1}^n$, measuring the first qubit of $Q_n |x, 0^(m - n) chevron.r$ yields $L(x)$ with probability at least $2 / 3$.
] <tcs-u9-def-bqp>

Because any classical reversible gate (Toffoli) is unitary and $H |0 chevron.r$ simulates an unbiased coin flip, $"P" subset.eq "BPP" subset.eq "BQP"$. On the upper side, quantum computation does not transcend polynomial space.

#theorem("BQP subset.eq PSPACE (Bernstein\u{2013}Vazirani)")[
  Every language in $"BQP"$ is decidable in deterministic polynomial space: $"BQP" subset.eq "PSPACE"$.
] <tcs-u9-thm-bqp-pspace>

#proof[
  Let $Q_n = U_T dots U_2 U_1$ be a quantum circuit of $T = "poly"(n)$ elementary gates on $m = "poly"(n)$ qubits acting on initial basis state $|z_0 chevron.r = |x, 0^(m - n) chevron.r$. The amplitude of any final basis state $|z_T chevron.r in {0, 1}^m$ expands as a *Feynman path sum* over intermediate basis strings $z_1, dots, z_(T - 1) in {0, 1}^m$:
  $
    chevron.l z_T | U_T dots U_1 | z_0 chevron.r = sum_(z_1, dots, z_(T - 1) in {0, 1}^m) product_(t = 1)^T chevron.l z_t | U_t | z_(t - 1) chevron.r.
  $
  Loop over accepting $z_T$ (those with $(z_T)_1 = 1$). For each $z_T$, enumerate the intermediate strings, accumulate its complex amplitude, square its modulus, and add that real number to a running probability sum. Keep only the current strings, product, amplitude sum, and probability sum. There are at most $2^(m T)$ path terms in total, each a product of $T$ bounded entries. Approximating the entries and rounding the arithmetic to $O(m T + log(T + 1))$ bits after the binary point suffices: choose the constant so that the error in each accumulated amplitude and each probability summand is below $2^(-m) / 100$, even after summing the errors from all paths to that basis state. The exact amplitudes have modulus at most $1$, so the error in the final probability is less than $1 / 6$. The integer parts also use at most $O(m T)$ bits since all partial path sums are bounded by the number of terms. Comparing to $1 / 2$ decides the language in polynomial space.
]

== Query Speedups: Deutsch--Jozsa and Simon's Algorithm <tcs-u9-sec-simon>

Given black-box oracle access to a function $f : {0, 1}^n -> {0, 1}^m$ via the unitary XOR oracle $U_f |x, y chevron.r = |x, y xor f(x) chevron.r$, quantum interference already gives exponential query speedups for *structured* promise problems.

#proposition("Deutsch\u{2013}Jozsa and Simon's algorithms")[
  + *(Deutsch--Jozsa)* Given $f : {0, 1}^n -> {0, 1}$ promised to be either *constant* or *balanced* ($|f^(-1)(1)| = 2^(n - 1)$), a single query to $U_f$ sandwiched by Hadamards ($H^(times.o n)$ on the input register and $H |1 chevron.r$ as phase kickback ancilla) outputs $0^n$ with probability $1$ if $f$ is constant and $0$ if $f$ is balanced.
  + *(Simon's problem)* Given $f : {0, 1}^n -> {0, 1}^n$ promised to satisfy $f(x) = f(y) <=> x xor y in {0^n, s}$ for an unknown period $s in FF_2^n without {0^n}$, there is a quantum algorithm finding $s$ with probability $>= 2 / 3$ using $O(n)$ queries and $"poly"(n)$ gates---whereas any classical randomized algorithm with the same success guarantee requires $Omega(2^(n / 2))$ queries.
] <tcs-u9-prop-simon>

#proof[
  *(Deutsch--Jozsa).* Preparing $H^(times.o n)|0^n chevron.r times.o H|1 chevron.r$, applying $U_f$ produces the phase kickback $2^(-n / 2) sum_x (-1)^(f(x)) |x chevron.r times.o H|1 chevron.r$. Applying $H^(times.o n)$ again sets the amplitude of $|0^n chevron.r$ to $2^(-n) sum_(x in {0, 1}^n) (-1)^(f(x))$, which equals $plus.minus 1$ if $f$ is constant and $0$ if $f$ is balanced.

  *(Simon's algorithm).* Start in $|0^n chevron.r |0^n chevron.r$, apply $H^(times.o n) times.o I$, apply $U_f$ to obtain $2^(-n / 2) sum_x |x chevron.r |f(x) chevron.r$, and measure the second register. Observing some value $f(x_0)$ collapses the first register to the $2$-element coset superposition $(|x_0 chevron.r + |x_0 xor s chevron.r) / sqrt(2)$. Applying $H^(times.o n)$ to the first register yields
  $
    frac(1, sqrt(2^(n + 1))) sum_(y in {0, 1}^n) ((-1)^(chevron.l x_0, y chevron.r) + (-1)^(chevron.l x_0 xor s, y chevron.r)) |y chevron.r = frac(1, sqrt(2^(n - 1))) sum_(y : chevron.l y, s chevron.r = 0) (-1)^(chevron.l x_0, y chevron.r) |y chevron.r.
  $
  Measuring outputs a uniformly random vector in $s^perp subset.eq FF_2^n$. The probability that $n + 2$ independent samples fail to span $s^perp$ is less than $1 / 8$: failure means some nonzero linear functional on this $(n - 1)$-dimensional space vanishes on every sample, and each such functional does so with probability $2^(-(n + 2))$. Gaussian elimination over $FF_2$ then recovers the unique nonzero orthogonal vector $s$.

  *(Classical lower bound for Simon's problem).* Draw $s$ uniformly from the nonzero vectors, then assign distinct uniformly random output labels to the pairs ${x, x xor s}$. Couple the algorithm to a simulation that ignores $s$ and answers each new input with a fresh uniformly chosen unused label (and each repeated input with its earlier label). The simulation agrees with the true oracle until two distinct queried inputs differ by $s$. Its coins and transcript, hence its query sequence and final guess, are independent of $s$. With at most $q$ queries, there are at most $q(q - 1) / 2$ possible pairwise differences, and the guess adds at most one more possible $s$. Thus the success probability under this input distribution is at most $(q(q - 1) / 2 + 1) / (2^n - 1)$. A success guarantee of $2 / 3$ on every input implies $q = Omega(2^(n / 2))$.
]

== Quantum Fourier Transform and Shor's Factoring Algorithm <tcs-u9-sec-shor>

Simon's algorithm finds a hidden period over $FF_2^n$; Peter Shor used the same interference principle with the *Quantum Fourier Transform* (QFT) over $ZZ_Q$ ($Q = 2^m$) to recover periods of modular exponentiation, yielding polynomial-time algorithms for integer factorization and discrete logarithms.

#definition("Quantum Fourier Transform (QFT)")[
  For $Q = 2^m$, the *Quantum Fourier Transform* on $m$ qubits is the unitary operator $"QFT"_Q$ mapping each computational basis state $|x chevron.r$ ($x in {0, 1, dots, Q - 1}$) to
  $
    "QFT"_Q |x chevron.r := frac(1, sqrt(Q)) sum_(y = 0)^(Q - 1) omega^(x y) |y chevron.r, quad omega := e^(2 pi i / Q).
  $
] <tcs-u9-def-qft>

Writing $x$ in binary $x_1 dots x_m$, the state $"QFT"_Q |x chevron.r$ factors completely as a times.o product of $m$ single-qubit states:
$
  "QFT"_Q |x_1 dots x_m chevron.r = frac(1, 2^(m / 2)) (|0 chevron.r + e^(2 pi i (0 . x_m)) |1 chevron.r) times.o (|0 chevron.r + e^(2 pi i (0 . x_(m - 1) x_m)) |1 chevron.r) times.o dots times.o (|0 chevron.r + e^(2 pi i (0 . x_1 dots x_m)) |1 chevron.r),
$
which is implemented by a quantum circuit of only $O(m^2)$ Hadamard and controlled-phase gates!

#theorem("Shor's period-finding and factoring theorem")[
  + *(Order / Period Finding)* Given $N >= 2$ and $a in ZZ_N^times$, let $n := ceil(log_2 N)$ and $r := min { k >= 1 | a^k equiv 1 mod N }$. The order $r$ can be found with probability at least $2 / 3$ using $O(log(n + 1))$ runs of a quantum circuit of size $O(n^3)$ and polynomial-time classical postprocessing.
  + *(Integer Factoring in $"BQP"$)* Any composite odd integer $N$ can be factored in polynomial quantum time with probability at least $2 / 3$.
] <tcs-u9-thm-shor>

#proof[
  *(Period finding).* Choose $Q = 2^m$ with $N^2 <= Q < 2 N^2$. Prepare $Q^(-1 / 2) sum_(x = 0)^(Q - 1) |x chevron.r |a^x mod N chevron.r$ (using reversible modular exponentiation in $O(n^3)$ gates) and measure the second register, observing $a^(x_0) mod N$ ($0 <= x_0 < r$). The first register collapses to the periodic superposition over $x_0 + j r$ ($0 <= j < A$, where $A = floor((Q - 1 - x_0) / r) + 1 approx Q / r$):
  $
    |phi chevron.r = frac(1, sqrt(A)) sum_(j = 0)^(A - 1) |x_0 + j r chevron.r.
  $
  Applying $"QFT"_Q$ gives amplitude
  $
    alpha_y = frac(omega^(x_0 y), sqrt(A Q)) sum_(j = 0)^(A - 1) omega^(j r y).
  $
  For each $c in {0, dots, r - 1}$ choose the nearest integer $y$ to $c Q / r$. These outcomes are distinct. Set $u := pi (r y / Q - c)$, so $|u| <= pi r / (2 Q)$. The geometric sum has modulus $|sin(A u) / sin u|$ (or $A$ if $u = 0$). As $Q / r - 1 <= A <= Q / r + 1$ and $r / Q <= 1 / 2$, we have $|A u| <= 3 pi / 4$. On this interval $|sin v| >= |v| / 4$ by concavity on $[0, 3 pi / 4]$, whereas $|sin u| <= |u|$. Thus $|alpha_y|^2 >= A / (16 Q) >= 1 / (32 r)$.

  If $a equiv 1 mod N$, return $r = 1$ directly. Otherwise, with probability $Omega(phi(r) / r) = Omega(1 / log(n + 1))$, the outcome above has $gcd(c, r) = 1$. Then $|y / Q - c / r| <= 1 / (2 Q) < 1 / (2 r^2)$, so Legendre's theorem puts $c / r$ among the continued-fraction convergents of $y / Q$. For each measured $y$, test every convergent denominator $d < N$ by checking $a^d equiv 1 mod N$. Every passing denominator is a multiple of $r$; on a good sample, $r$ itself passes. Taking the smallest passing denominator over $O(log(n + 1))$ independent samples returns $r$ with probability at least $2 / 3$; if none passes, report failure. The classical tests take polynomial time. In a fixed universal gate set, approximating each QFT phase gate to error $O(1 / (n^2 log(n + 1)))$ with sufficiently small constant preserves the single-run success bound up to a constant factor. Solovay--Kitaev overhead gives only $O(n^2 "polylog"(n))$ gates for the QFT, within the $O(n^3)$ per-run bound.

  *(Reduction from Factoring to Order Finding).* Test for prime powers classically by perfect-power tests and primality testing. For an odd composite $N$ with at least two distinct prime divisors, choose $a$ uniformly from ${1, dots, N - 1}$. If $gcd(a, N) > 1$, it gives a nontrivial factor. Otherwise $a$ is uniform in $ZZ_N^times$. By the Chinese Remainder Theorem, its residues at the distinct prime-power factors of $N$ are independent uniform units. Write $t_i$ for the exponent of $2$ in the order of the $i$th residue. The unit group of each odd prime power is cyclic of even order, so under the uniform distribution no single value of $t_i$ has probability more than $1 / 2$: half the elements have the largest possible $t_i$, and all others together have the remaining half. Thus with probability at least $1 / 2$, the $t_i$ are not all equal. Then $r$ is even and $a^(r / 2)$ equals $-1$ on the components with maximal $t_i$ and $+1$ on the others, so $gcd(a^(r / 2) - 1, N)$ is a nontrivial factor.

  With the order-finder's success probability, each trial splits $N$ with probability at least $1 / 3$. Verify each proposed factor by division, repeat independent trials as needed, and recurse on the verified factors, using classical primality tests to stop. There are at most $O(n)$ splits, so $O(log(n + 1))$ trials per split make the total failure probability at most $1 / 3$ by a union bound.
]

== Grover's Search and the BBBV Lower Bound <tcs-u9-sec-grover>

Does quantum computing solve $"NP"$-complete problems in polynomial time? For *unstructured* black-box search---finding a marked element $x^* in {0, 1}^n$ ($N = 2^n$) given oracle $O_f |x chevron.r = (-1)^(f(x)) |x chevron.r$---Lov Grover achieved a *quadratic* speedup $O(sqrt(N))$, and Bennett, Bernstein, Brassard, and Vazirani (BBBV) proved that no quantum algorithm can do better.

#theorem("Grover's search algorithm")[
  Given phase-oracle access to $f : {0, 1}^n -> {0, 1}$ with a unique marked input $x^*$ and $N = 2^n >= 2$, iterating the Grover operator $G := D O_f$---where $D := 2 |s chevron.r chevron.l s| - I$ is reflection about the uniform superposition $|s chevron.r = H^(times.o n) |0^n chevron.r$---exactly $k := floor((pi / 4) / theta)$ times, with $theta := arcsin(1 / sqrt(N))$, finds $x^*$ with probability at least $1 - 1 / N$. If $N = 1$, simply output the only item.
] <tcs-u9-thm-grover>

#proof[
  For $N >= 2$, let $|w chevron.r := |x^* chevron.r$ and let $|u chevron.r := (N - 1)^(-1 / 2) sum_(x != x^*) |x chevron.r$ be the normalized superposition of unmarked states. Then $|s chevron.r = sin(theta) |w chevron.r + cos(theta) |u chevron.r$ where $sin(theta) = 1 / sqrt(N)$ ($theta in (0, pi / 2)$). Within the $2$-dimensional real plane $"span"{|u chevron.r, |w chevron.r}$, the oracle $O_f = I - 2 |w chevron.r chevron.l w|$ is reflection across $|u chevron.r$, and the diffusion operator $D = 2 |s chevron.r chevron.l s| - I$ is reflection across $|s chevron.r$. The composition of two reflections across lines separated by angle $theta$ is a rotation by $2 theta$ toward $|w chevron.r$! Hence after $k$ iterations,
  $
    G^k |s chevron.r = sin((2 k + 1) theta) |w chevron.r + cos((2 k + 1) theta) |u chevron.r.
  $
  Choosing $k = floor((pi / 4) / theta) = O(sqrt(N))$ puts $(2 k + 1) theta$ within $theta$ of $pi / 2$, so the measurement probability $sin^2((2 k + 1) theta) >= cos^2(theta) = 1 - 1 / N$.
]

#theorem("BBBV quantum search lower bound")[
  Every quantum query algorithm finding a unique marked item in a database of size $N$ with probability at least $2 / 3$ requires $Omega(sqrt(N))$ queries to $O_f$.
] <tcs-u9-thm-bbbv>

#proof[
  Let a $T$-query algorithm alternate oracle calls with oracle-independent unitaries, starting from a common initial state. Let $|psi_t^emptyset chevron.r$ be its state after $t$ queries and the following oracle-independent unitary for the *empty* oracle $O_emptyset = I$ (no marked item), and let $|psi_t^y chevron.r$ be the analogous state for the oracle $O_y$ marking only $y$. By the triangle inequality and unitarity of each step,
  $
    || |psi_T^y chevron.r - |psi_T^emptyset chevron.r ||_2 <= sum_(t = 0)^(T - 1) || (O_y - I) |psi_t^emptyset chevron.r ||_2 = 2 sum_(t = 0)^(T - 1) || Pi_y |psi_t^emptyset chevron.r ||_2,
  $
  where $Pi_y$ projects onto the query register being $|y chevron.r$ (since $(O_y - I)$ flips only the sign of $|y chevron.r$). Squaring and applying Cauchy--Schwarz across $t = 0, dots, T - 1$ gives
  $
    || |psi_T^y chevron.r - |psi_T^emptyset chevron.r ||_2^2 <= 4 T sum_(t = 0)^(T - 1) || Pi_y |psi_t^emptyset chevron.r ||_2^2.
  $
  Summing over all $N$ possible marked elements $y in {1, dots, N}$, since $sum_(y = 1)^N ||Pi_y |psi_t^emptyset chevron.r||_2^2 = || |psi_t^emptyset chevron.r ||_2^2 = 1$ for every $t$, we obtain
  $
    sum_(y = 1)^N || |psi_T^y chevron.r - |psi_T^emptyset chevron.r ||_2^2 <= 4 T^2.
  $
  Let $p_emptyset(y)$ be the probability that the final measurement outputs label $y$ under $O_emptyset$. At most two labels have $p_emptyset(y) > 1 / 3$. Averaging the squared norm bound over the remaining at least $N - 2$ labels gives a $y^*$ with $|| |psi_T^(y^*) chevron.r - |psi_T^emptyset chevron.r ||_2 <= 2 T / sqrt(N - 2)$ for $N >= 3$. Its output probability under $O_(y^*)$ is at least $2 / 3$, so the two output distributions have total variation distance at least $1 / 3$. This distance is at most the state-vector norm difference, hence $T = Omega(sqrt(N))$.
]

#key-idea[
  Quantum computation replaces classical $ell_1$ probabilities with complex $ell_2$ amplitudes governed by unitary circuits. Linearity forbids cloning; Feynman path summation bounds $"BQP" subset.eq "PSPACE"$; interference over algebraic groups yields Simon's query speedup and Shor's polynomial-time factoring via QFT; and geometric amplitude amplification gives an optimal $Theta(sqrt(N))$ quadratic speedup for unstructured search (Grover + BBBV).
]

#reference-note[
  Quantum postulates, No-Cloning, $"BQP" subset.eq "PSPACE"$, Deutsch--Jozsa, Simon, QFT, Shor, Grover, and BBBV follow Nielsen--Chuang [7, Chapters 1, 2, 5, 6], Arora--Barak [4, Chapter 10], and Barak [1, Chapter 20].
]

== Exercises <tcs-u9-sec-exercises>

#exercise("Entanglement of the Bell state \u{25C6}")[
  Prove that the Bell state $|Phi^+ chevron.r = (|00 chevron.r + |11 chevron.r) / sqrt(2)$ cannot be written as $(alpha |0 chevron.r + beta |1 chevron.r) times.o (gamma |0 chevron.r + delta |1 chevron.r)$ for any $alpha, beta, gamma, delta in CC$.
] <tcs-u9-exer-bell>

#exercise("Unitarity of QFT \u{25C6}")[
  Verify directly from @tcs-u9-def-qft that $"QFT"_Q^dagger "QFT"_Q = I_Q$.
] <tcs-u9-exer-qft-unitary>

#exercise("Grover with M marked items \u{25C6}")[
  Generalize @tcs-u9-thm-grover to the case where $f$ has $M$ marked elements ($1 <= M <= N / 2$) by setting $|w chevron.r := M^(-1 / 2) sum_(f(x) = 1) |x chevron.r$, and show that $O(sqrt(N / M))$ iterations suffice.
] <tcs-u9-exer-grover-multi>

#exercise("Total variation distance bound from L2 distance")[
  Prove that for any two unit vectors $|psi chevron.r, |phi chevron.r in CC^N$, the total variation distance between their computational-basis measurement distributions satisfies $frac(1, 2) sum_x | |psi_x|^2 - |phi_x|^2 | <= || |psi chevron.r - |phi chevron.r ||_2$.
] <tcs-u9-exer-tv-l2>

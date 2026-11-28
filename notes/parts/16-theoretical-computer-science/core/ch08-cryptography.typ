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

= Foundations of Modern Cryptography <tcs-u8-chapter>

Shannon proved that *information-theoretic* (perfect) secrecy requires a shared secret key at least as long as the message itself---the one-time pad. Modern cryptography escapes this barrier by replacing unbounded adversaries with *polynomial-time* adversaries: if certain functions are easy to compute in the forward direction yet intractable to invert on average (*one-way functions*), a short $n$-bit key can stretch into an arbitrary polynomial number of cryptographically indistinguishable pseudorandom bits, unlocking symmetric encryption, authentication, commitments, and zero-knowledge proofs for all of $"NP"$.

#prerequisites[
  - *Formal Core prerequisites:* Randomized computation and PRGs (Chapter 5), elementary probability and Chebyshev's inequality (#part-ref(<ps-u1-unit>, [Part XI, Chapter 1])), and modular arithmetic / linear algebra over $FF_2$ (Part IV).
]

#reading-guide((
  ([Negligible functions, indistinguishability, hybrid lemma], [Katz--Lindell [5, Ch. 3]; Goldreich [6, Ch. 3]], [Proved in full]),
  ([One-way functions and Goldreich--Levin hardcore predicate], [Arora--Barak [4, #("\u{00A7}")9.3]; Goldreich [6, #("\u{00A7}")2.5]], [Proved in full]),
  ([PRG construction, length extension, PRFs, IND-CPA security], [Katz--Lindell [5, Ch. 3]; Barak [1, Ch. 19]], [PRG extension & CPA proved; GGM sketched]),
  ([Public-key crypto: Diffie--Hellman, RSA, and LWE lattices], [Katz--Lindell [5, Chs. 8, 11]; Regev (2005)], [Definitions and worst-case-to-average-case overview]),
))

== Negligible Functions, Indistinguishability, and the Hybrid Lemma <tcs-u8-sec-indist>

#definition("Negligible function and computational indistinguishability")[
  A function $mu : NN -> RR_(>= 0)$ is *negligible* (written $mu(n) = "negl"(n)$) if for every constant $c > 0$, there exists $n_0$ such that $mu(n) < n^(-c)$ for all $n >= n_0$.
  Two distribution ensembles $X = (X_n)_(n >= 1)$ and $Y = (Y_n)_(n >= 1)$ over ${0, 1}^("poly"(n))$ are *computationally indistinguishable*, written $X approx_c Y$, if for every probabilistic polynomial-time (PPT) distinguisher $D$,
  $
    |"Pr"[D(1^n, X_n) = 1] - "Pr"[D(1^n, Y_n) = 1]| = "negl"(n).
  $
] <tcs-u8-def-indist>

The single most ubiquitous proof technique in cryptography is the *hybrid argument*, which bounds the distinguishing advantage between two endpoints of a polynomial-length chain of intermediate distributions.

#lemma("Hybrid lemma")[
  Let $H^((0)), H^((1)), dots, H^((m))$ be a sequence of $m + 1$ distribution ensembles with $m = m(n) = "poly"(n)$. For every distinguisher $D$,
  $
    |"Pr"[D(H^((0))) = 1] - "Pr"[D(H^((m))) = 1]| <= sum_(i = 1)^m |"Pr"[D(H^((i - 1))) = 1] - "Pr"[D(H^((i))) = 1]|.
  $
  In particular, if $H^((i - 1)) approx_c H^((i))$ uniformly (with a common negligible bound $epsilon(n)$ for all $i$), then $H^((0)) approx_c H^((m))$.
] <tcs-u8-lem-hybrid>

#proof[
  Write $"Pr"[D(H^((0))) = 1] - "Pr"[D(H^((m))) = 1] = sum_(i=1)^m ("Pr"[D(H^((i - 1))) = 1] - "Pr"[D(H^((i))) = 1])$ as a telescoping sum and apply the triangle inequality. If each adjacent difference is at most $epsilon(n) = "negl"(n)$ and $m(n) <= n^c$, then $m(n) epsilon(n)$ is still negligible: for any $k$, $epsilon(n) < n^(-(k + c))$ for large $n$, giving $m(n) epsilon(n) < n^(-k)$.
]

== One-Way Functions and the Goldreich--Levin Theorem <tcs-u8-sec-owf>

#definition("One-way function (OWF) and hardcore predicate")[
  A polynomial-time computable function $f : {0, 1}^* -> {0, 1}^*$ is a *one-way function* if for every PPT adversary $A$, writing $x' := A(1^n, f(x))$,
  $
    "Pr"_(x <--_R {0, 1}^n) [|x'| = n "and" f(x') = f(x)] = "negl"(n).
  $
  If $f$ is additionally length-preserving and bijective on each ${0, 1}^n$, it is a *one-way permutation* (OWP).
  A polynomial-time predicate $b : {0, 1}^* -> {0, 1}$ is a *hardcore predicate* for $f$ if for every PPT predictor $B$,
  $
    "Pr"_(x <--_R {0, 1}^n) [B(1^n, f(x)) = b(x)] <= 1 / 2 + "negl"(n).
  $
] <tcs-u8-def-owf>

Notice that the existence of OWFs implies $"P" != "NP"$ (inverting $f$ is an $"NP"$ search problem), and in fact demands *average-case* hardness rather than merely worst-case hardness. Even if $f(x)$ is hard to invert completely, $f(x)$ could still leak half of the bits of $x$! Oded Goldreich and Leonid Levin proved that *every* OWF acquires a universal hardcore bit after taking a random inner product over $FF_2$.

#theorem("Goldreich\u{2013}Levin hardcore predicate theorem")[
  Let $f : {0, 1}^* -> {0, 1}^*$ be any one-way function, and define $g(x, r) := (f(x), r)$ for $|x| = |r| = n$. View $g$ as an even-length family, extending to odd lengths by copying an extra bit unchanged. Then $g$ is a one-way function, and the inner product modulo $2$,
  $
    b(x, r) := chevron.l x, r chevron.r = sum_(i=1)^n x_i r_i mod 2,
  $
  is a hardcore predicate for $g$.
] <tcs-u8-thm-goldreich-levin>

#proof[
  To invert $g$ on $(f(x), r)$ is to find a same-length preimage of $f(x)$: an inverter for $f$ can supply its own independent uniform $r$, call the inverter for $g$, and return its first component. Thus $g$ is one-way.

  Suppose a PPT predictor $B$ satisfies $"Pr"_(x, r)[B(1^(2 n), f(x), r) = chevron.l x, r chevron.r] >= 1 / 2 + epsilon$, where $epsilon = n^(-c)$ for some constant $c$ and infinitely many $n$. By averaging, for each such $n$ at least an $epsilon / 2$ fraction of inputs $x in {0, 1}^n$ satisfy $"Pr"_r[B(1^(2 n), f(x), r) = chevron.l x, r chevron.r] >= 1 / 2 + epsilon / 2$ (the probabilities also include the predictor's coins). Fix such a good $x$ and write $y := f(x)$. We design a PPT inverter $A(1^n, y)$ that recovers a preimage with constant probability on such inputs:

  Set $k := ceil(log_2(2 n / epsilon^2 + 1))$, so $m := 2^k - 1 = O(n / epsilon^2) = "poly"(n)$.
  + Sample $k$ independent uniformly random vectors $s_1, dots, s_k <--_R FF_2^n$, and let the unknown $k$ inner products be $sigma_j := chevron.l x, s_j chevron.r in FF_2$ for $j = 1, dots, k$. Try the recovery below for all $2^k = "poly"(n)$ guesses for $(sigma_1, dots, sigma_k)$, then test $f(hat(x)) = y$ on each candidate.
  + For every nonempty subset $S subset.eq {1, dots, k}$, define $r_S := plus.o.big_(j in S) s_j in FF_2^n$ and $sigma_S := plus.o.big_(j in S) sigma_j$. Notice that the $m = 2^k - 1$ vectors $(r_S)_(S != emptyset)$ are *pairwise independent* and uniformly distributed in $FF_2^n$, and when our guesses are right, $sigma_S = chevron.l x, r_S chevron.r$ for every $S$!
  + For each coordinate $i in {1, dots, n}$ (with standard basis vector $e_i$), notice $x_i = chevron.l x, e_i chevron.r = chevron.l x, r_S xor e_i chevron.r xor sigma_S$. Compute the estimate $hat(x)_(i, S) := B(1^(2 n), y, r_S xor e_i) xor sigma_S$ using fresh independent predictor coins for every call, and set $hat(x)_i$ to be the majority vote over all $S$.

  Analyze recovery for the tuple of correct parities. Let $Z_S in {0, 1}$ indicate that $B(1^(2 n), y, r_S xor e_i) = chevron.l x, r_S xor e_i chevron.r$. Since each $r_S xor e_i$ is uniform, $p := EE[Z_S] >= 1 / 2 + epsilon / 2$. Pairwise independence of these vectors together with independence of the predictor coins gives pairwise independence of the $Z_S$. Thus for $Z := sum_S Z_S$ we have $"Var"(Z) = sum_S "Var"(Z_S) <= m / 4$. By Chebyshev's inequality (#part-ref(<ps-u1-unit>, [Part XI, Chapter 1])),
  $
    "Pr"[hat(x)_i != x_i] <= "Pr"[Z <= m / 2] <= "Pr"[|Z - m p| >= m epsilon / 2] <= frac(m / 4, m^2 epsilon^2 / 4) = frac(1, m epsilon^2) <= frac(1, 2 n).
  $
  By a union bound over all $n$ coordinates $i = 1, dots, n$, the candidate obtained from the correct tuple equals $x$ with probability at least $1 - n dot.c (1 / (2 n)) = 1 / 2$. Trying all $2^k = "poly"(n)$ tuples $(sigma_1, dots, sigma_k)$ and verifying $f(hat(x)) = y$ inverts $f$ with overall probability at least $(epsilon / 2) dot.c (1 / 2) = epsilon / 4$, contradicting one-wayness of $f$. For odd lengths the same argument applies after conditioning on the extra bit (one of its two values retains at least the average predictor advantage).
]

== PRGs, Length Extension, PRFs, and Semantic Security <tcs-u8-sec-crypto-primitives>

A *cryptographic PRG* is a deterministic polynomial-time map $G : {0, 1}^n -> {0, 1}^(ell(n))$ with $ell(n) > n$ such that $G(U_n) approx_c U_(ell(n))$. Given any one-way permutation $f$ with hardcore predicate $b$, the *Blum--Micali single-bit PRG* $G_1(s) := (f(s), b(s))$ stretches $n$ bits to $n + 1$ bits: indeed, since $f(U_n) = U_n$, distinguishing $(f(s), b(s))$ from $(f(s), u)$ immediately gives a predictor for $b(s)$ from $f(s)$! (By H#("\u{00E5}")stad--Impagliazzo--Levin--Luby, PRGs exist from *any* OWF, not just OWPs.) Once we have even a $1$-bit stretch, we can stretch to *any* polynomial length $p(n) > n$.

#theorem("PRG length extension")[
  If $G : {0, 1}^n -> {0, 1}^(n + 1)$ is a cryptographic PRG, then for every integer-valued polynomial $p(n) > n$, the iterated generator $G^(p) : {0, 1}^n -> {0, 1}^(p(n))$ defined by setting $s_0 := s$, $(s_i, b_i) := G(s_(i - 1))$ (with $|s_i| = n$ and $b_i in {0, 1}$), and outputting $(b_1, b_2, dots, b_(p(n)))$ is a cryptographic PRG.
] <tcs-u8-thm-prg-extension>

#proof[
  For $k = 0, 1, dots, p(n)$, define the hybrid distribution $H^((k))$ on ${0, 1}^(p(n))$ by choosing its first $k$ bits uniformly at random $(u_1, dots, u_k) <--_R {0, 1}^k$, drawing a fresh seed $s_k <--_R {0, 1}^n$, and generating the remaining $p(n) - k$ bits $(b_(k + 1), dots, b_(p(n)))$ by iterating $G$ from $s_k$. Notice $H^((0)) = G^(p)(U_n)$ and $H^((p(n))) = U_(p(n))$.

  Fix a uniform PPT distinguisher $D$. On input $(1^n, z, b)$, the reduction $D'$ samples a uniform index $k$ from ${1, dots, M}$, where $M := 2^(ceil(log_2 p(n)))$, and returns $0$ if $k > p(n)$. Otherwise it samples a uniform prefix $(u_1, dots, u_(k - 1))$, sets $b_k := b$, generates the remaining bits by iterating $G$ from $z$, and runs $D$ on $1^n$ and the resulting string. For fixed $k <= p(n)$ the input to $D$ has law $H^((k - 1))$ if $(z, b)$ is the PRG output and law $H^((k))$ if it is uniform. Writing $a_k := "Pr"[D(1^n, H^((k))) = 1]$, the signed acceptance gap of $D'$ is
  $
    frac(1, M) sum_(k = 1)^(p(n)) (a_(k - 1) - a_k) = frac(a_0 - a_(p(n)), M).
  $
  PRG security makes the absolute value of this gap negligible, and $M < 2 p(n)$ is polynomial, so $G^(p)(U_n) approx_c U_(p(n))$.
]

From a length-doubling PRG $G(s) = (G_0(s), G_1(s)) in {0, 1}^n times {0, 1}^n$, Goldreich, Goldwasser, and Micali (GGM) construct a *pseudorandom function* (PRF) family $F_k : {0, 1}^n -> {0, 1}^n$ by walking a depth-$n$ binary tree: $F_k(x_1 dots x_n) := G_(x_n)(dots G_(x_2)(G_(x_1)(k)) dots)$. No PPT oracle distinguisher can tell $F_k(dot)$ from a truly random function $R : {0, 1}^n -> {0, 1}^n$ (proved by a hybrid over the $n$ tree levels).

#proposition("IND-CPA symmetric encryption from a PRF")[
  Given a PRF family ${F_k}$, the randomized symmetric encryption scheme $"Enc"_k(m) := (r, F_k(r) xor m)$ (drawing fresh $r <--_R {0, 1}^n$ for each encryption of $m in {0, 1}^n$) and $"Dec"_k(r, c) := F_k(r) xor c$ is *IND-CPA secure*: no PPT adversary with an encryption oracle can distinguish encryptions of two chosen messages $m_0, m_1$ with advantage better than $"negl"(n)$.
] <tcs-u8-prop-ind-cpa>

#proof[
  Replace $F_k$ by a truly random function $R : {0, 1}^n -> {0, 1}^n$; by PRF security, any PPT adversary's advantage changes by at most $"negl"(n)$. Under $R$, let $q = "poly"(n)$ be the number of oracle queries made by the adversary with nonces $r_1, dots, r_q$, and let $r^*$ be the fresh nonce in the challenge ciphertext $(r^*, R(r^*) xor m_b)$. The collision event $r^* in {r_1, dots, r_q}$ occurs with probability at most $q / 2^n = "negl"(n)$. Conditioned on no collision, $R(r^*)$ is an independent uniform one-time pad, so $R(r^*) xor m_0$ and $R(r^*) xor m_1$ have *identical* distributions, giving advantage $0$. Overall IND-CPA advantage is at most $q / 2^n + "negl"(n) = "negl"(n)$.
]

A PRG $G : {0, 1}^n -> {0, 1}^(3 n)$ also yields *Naor's bit commitment scheme* (used in @tcs-u6-ex-zk to build zero-knowledge proofs for all of $"NP"$): receiver sends $r <--_R {0, 1}^(3 n)$; to commit to $b in {0, 1}$, sender picks $s <--_R {0, 1}^n$ and sends $G(s)$ if $b = 0$ and $G(s) xor r$ if $b = 1$. Statistical binding holds because at most $2^(2 n)$ values of $r$ equal $G(s_0) xor G(s_1)$ out of $2^(3 n)$, and computational hiding follows directly from $G(U_n) approx_c U_(3 n)$.

== Public-Key Cryptography and Lattice Assumptions <tcs-u8-sec-pkc>

Symmetric primitives all live in Impagliazzo's *Minicrypt* (equivalent to OWFs). *Public-key encryption* (encrypting with a public key $"pk"$ without sharing a secret beforehand) requires richer algebraic *trapdoor* structure:
- *Diffie--Hellman / ElGamal:* In a cyclic group $G = chevron.l g chevron.r$ of prime order $q$, the *Decisional Diffie--Hellman (DDH)* assumption states that $(g^a, g^b, g^(a b)) approx_c (g^a, g^b, g^c)$ for uniform $a, b, c in ZZ_q$, yielding CPA-secure ElGamal encryption $(g^r, h^r dot.c m)$ for public key $h = g^x$.
- *RSA trapdoor permutation:* For distinct large primes $p, q$ with $N = p q$ and a public exponent $e > 1$ coprime to $phi(N)$, the map $x |-> x^e mod N$ permutes $ZZ_N^times$, with inverse exponent $d = e^(-1) mod phi(N)$. For standard RSA key generation, the RSA assumption is that inverting this permutation on a random input without the trapdoor is hard. Shor's quantum algorithm solves both integer factoring (which reveals the RSA trapdoor) and discrete logarithms in polynomial time (Chapter 9).
- *Post-quantum Lattice Cryptography (Learning With Errors, LWE):* For suitable parameters, including a modulus $q = "poly"(n)$, the *decisional LWE assumption* says that polynomially many samples $(a_i, chevron.l a_i, s chevron.r + e_i mod q)$ are computationally indistinguishable from independent uniform samples in $ZZ_q^n times ZZ_q$. All samples share one uniform secret $s in ZZ_q^n$; the $a_i$ are independent and uniform in $ZZ_q^n$, and the $e_i$ are independent draws from a discrete Gaussian error distribution. Regev gave a quantum reduction from suitable worst-case lattice problems (approximate $"GapSVP"$ and $"SIVP"$) to average-case LWE. LWE remains resistant to known quantum algorithms and underlies constructions for *Fully Homomorphic Encryption* (computing arbitrary circuits directly on ciphertexts).

#key-idea[
  Modern cryptography is complexity theory turned constructive: Goldreich--Levin supplies a hardcore bit for an augmented one-way function. For one-way permutations, the Blum--Micali construction gives a one-bit stretch; the HILL theorem gives PRGs from general one-way functions. Hybrid length extension gives arbitrary polynomial stretch, GGM builds PRFs, and these primitives yield IND-CPA encryption and commitments. Structured assumptions (DDH, RSA, LWE) further unlock public-key and post-quantum cryptography.
]

#reference-note[
  Indistinguishability, OWFs, Goldreich--Levin, PRGs, PRFs, IND-CPA, commitments, and public-key/LWE foundations follow Katz--Lindell [5, Chapters 3, 7, 8, 11], Goldreich [6, Chapters 2--3], Arora--Barak [4, Chapter 9], and Barak [1, Chapter 19].
]

== Exercises <tcs-u8-sec-exercises>

#exercise("Closure properties of negligible functions \u{25C6}")[
  Prove that if $mu_1, mu_2$ are negligible and $p$ is a nonnegative polynomial, then $mu_1 + mu_2$ and $p dot.c mu_1$ are negligible. Give an example of a function $mu(n) > 0$ that is negligible yet decays strictly slower than $2^(-n)$.
] <tcs-u8-exer-negl>

#exercise("Why deterministic encryption cannot be IND-CPA secure \u{25C6}")[
  Prove that no stateless *deterministic* symmetric encryption scheme with two distinct equal-length messages can satisfy IND-CPA security.
] <tcs-u8-exer-det-cpa>

#exercise("Strong OWF from a weak OWF (Yao amplification)")[
  Suppose $f$ is a *weak* OWF: every PPT inverter fails with probability at least $1 / q(n)$ on $x <--_R {0, 1}^n$. Explain why defining $F(x_1, dots, x_t) := (f(x_1), dots, f(x_t))$ with $t = n q(n)$ amplifies inversion failure from $1 / q(n)$ to $1 - "negl"(n)$.
] <tcs-u8-exer-weak-owf>

#exercise("Perfect secrecy requires key length >= message length (Shannon) \u{25C6}")[
  Prove Shannon's theorem: if a symmetric encryption scheme achieves *perfect secrecy* (for every message distribution and every ciphertext $c$ of positive probability, $"Pr"[M = m | C = c] = "Pr"[M = m]$), then the key space size satisfies $|cal(K)| >= |cal(M)|$.
] <tcs-u8-exer-shannon-otp>

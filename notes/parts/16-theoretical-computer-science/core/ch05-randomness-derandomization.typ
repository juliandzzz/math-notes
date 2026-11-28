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

= Randomized Computation and Derandomization <tcs-u5-chapter>

Allowing an algorithm to flip unbiased random coins dramatically simplifies primality testing, polynomial identity checking, routing, and symmetry breaking (as in #part-ref(<dm-sb-chapter>, [Part XII, Chapter 11])). Does randomness genuinely expand what is computable in polynomial time, or can every efficient randomized algorithm be *derandomized* into a deterministic one? Surprisingly, complexity theory offers strong evidence for the latter: $"BPP"$ sits inside both $"P/poly"$ and $Sigma_2^p inter Pi_2^p$, expander random walks slash randomness exponentially, and under plausible circuit lower bounds, *hardness implies randomness* ($"P" = "BPP"$).

#prerequisites[
  - *Formal Core prerequisites:* Boolean circuits (@tcs-u2-chapter), $"PH"$ (@tcs-u4-def-ph), concentration inequalities (#part-ref(<ps-u1-unit>, [Part XI, Chapter 1])), spectral graph theory and expanders (#part-ref(<dm-s-chapter>, [Part XII, Chapter 8])), and polynomials over fields (Part IV, Chapter 2).
]

#reading-guide((
  ([$"BPP"$, $"RP"$, $"ZPP"$, and Chernoff error amplification], [Arora--Barak [4, #("\u{00A7}")#("\u{00A7}")7.1--7.4]; Barak [1, Ch. 16]], [Proved in full]),
  ([Adleman ($"BPP" subset.eq "P/poly"$) and Sipser--G#("\u{00E1}")cs--Lautemann], [Arora--Barak [4, #("\u{00A7}")#("\u{00A7}")7.5--7.6]], [Proved in full]),
  ([Schwartz--Zippel lemma and Polynomial Identity Testing], [Arora--Barak [4, #("\u{00A7}")7.2.2]; Motwani--Raghavan [9]], [Proved in full]),
  ([Expander random-walk randomness recycling], [Arora--Barak [4, #("\u{00A7}")21.2]; Vadhan [10, Ch. 4]], [Proved in full via spectral gap]),
  ([Pseudorandom generators and Nisan--Wigderson], [Arora--Barak [4, Ch. 20]; Barak [1, Ch. 18]], [Definitions and hardness-vs-randomness proof sketch]),
))

== Probabilistic Complexity Classes and Amplification <tcs-u5-sec-bpp>

A *probabilistic Turing machine* (PTM) running in polynomial time $p(n)$ is equivalently a deterministic polynomial-time machine $M(x, r)$ taking an input $x in {0, 1}^n$ together with a uniformly random bitstring $r <--_R {0, 1}^(p(n))$.

#definition("Randomized complexity classes BPP, RP, coRP, and ZPP")[
  Let $L subset.eq {0, 1}^*$ be a language:
  + $L in "BPP"$ (*bounded-error probabilistic polynomial time*) if there is a polynomial-time PTM $M$ such that for all $x in {0, 1}^*$, $"Pr"_r [M(x, r) = L(x)] >= 2 / 3$.
  + $L in "RP"$ (*one-sided error*) if $x in L => "Pr"_r [M(x, r) = 1] >= 1 / 2$ and $x in.not L => "Pr"_r [M(x, r) = 1] = 0$. Define $"coRP" := { overline(L) | L in "RP" }$.
  + $L in "ZPP"$ (*zero-error / Las Vegas*) if $L in "RP" inter "coRP"$ (equivalently, $M$ always outputs the exact answer $L(x)$ in *expected* polynomial time).
] <tcs-u5-def-bpp>

By definition, $"P" subset.eq "ZPP" subset.eq "RP" subset.eq "NP"$ and $"RP" union "coRP" subset.eq "BPP"$. The threshold $2 / 3$ in $"BPP"$ is completely arbitrary: any inverse-polynomial advantage above $1 / 2$ amplifies to exponentially small error.

#theorem("Error amplification for BPP")[
  Suppose a polynomial-time PTM $M$ decides $L$ with success probability at least $1 / 2 + 1 / q(n)$ for a polynomial $q(n)$. Then for every polynomial $s(n)$, there exists a polynomial-time PTM $M'$ deciding $L$ with error probability at most $2^(-s(n))$.
] <tcs-u5-thm-amplification>

#proof[
  Run $M$ independently $t := ceil(2 q(n)^2 s(n) ln 2)$ times on fresh random tapes $r_1, dots, r_t$ and output the majority vote. Let $X_i in {0, 1}$ indicate the event $M(x, r_i) != L(x)$, so $X_1, dots, X_t$ are independent Bernoulli random variables with $mu := EE[sum_(i=1)^t X_i] <= (1 / 2 - 1 / q(n)) t$. The majority vote errs only if $sum_(i=1)^t X_i >= t / 2$, which implies $sum_(i=1)^t (X_i - EE[X_i]) >= t / q(n)$. By Hoeffding's inequality (#part-ref(<ps-u1-unit>, [Part XI, Chapter 1])),
  $
    "Pr"[sum_(i=1)^t X_i >= t / 2] <= exp(- (2 (t / q(n))^2) / t) = exp(- (2 t) / q(n)^2) <= 2^(-s(n)).
  $
  Since $t = "poly"(n)$, $M'$ runs in polynomial time.
]

== Adleman's Theorem and Sipser--G#("\u{00E1}")cs--Lautemann <tcs-u5-sec-adleman-sgl>

Error amplification immediately yields two landmark structural inclusions constraining the power of randomness.

#theorem("Adleman's theorem (BPP subset.eq P/poly)")[
  Every language in $"BPP"$ has polynomial-size Boolean circuits: $"BPP" subset.eq "P/poly"$.
] <tcs-u5-thm-adleman>

#proof[
  Let $L in "BPP"$. By @tcs-u5-thm-amplification, there is a polynomial-time PTM $M(x, r)$ with $|r| = m(n) = "poly"(n)$ such that for every $x in {0, 1}^n$, $"Pr"_r [M(x, r) != L(x)] < 2^(-n)$. Call a random string $r in {0, 1}^(m(n))$ *bad* for $x$ if $M(x, r) != L(x)$. By the union bound over all $2^n$ inputs $x in {0, 1}^n$,
  $
    "Pr"_(r <--_R {0, 1}^(m(n))) [exists x in {0, 1}^n, M(x, r) != L(x)] <= sum_(x in {0, 1}^n) "Pr"_r [M(x, r) != L(x)] < 2^n dot.c 2^(-n) = 1.
  $
  Therefore there exists a *single* good string $r_n^* in {0, 1}^(m(n))$ such that $M(x, r_n^*) = L(x)$ for *every* $x in {0, 1}^n$. Compiling the polynomial-time deterministic machine $M(dot, dot)$ into a circuit (@tcs-u2-thm-p-in-ppoly) and hardwiring $r_n^*$ yields a polynomial-size circuit $C_n$ deciding $L inter {0, 1}^n$.
]

#theorem("Sipser\u{2013}G\u{00E1}cs\u{2013}Lautemann theorem (BPP subset.eq Sigma_2^p inter Pi_2^p)")[
  $"BPP" subset.eq Sigma_2^p inter Pi_2^p$.
] <tcs-u5-thm-sgl>

#proof[
  Since $"BPP"$ is closed under complement, it suffices to prove $"BPP" subset.eq Sigma_2^p$. Let $L in "BPP"$. By @tcs-u5-thm-amplification, obtain a polynomial-time PTM $M(x, r)$ using $m = m(n) = "poly"(n)$ random bits with error probability strictly less than $2^(-n)$. Pad with a dummy random bit if necessary so that $m >= 1$. For any $x in {0, 1}^n$, let $A_x := { r in {0, 1}^m | M(x, r) = 1 } subset.eq FF_2^m$ be its accepting set. If $x in L$, then $|A_x| > (1 - 2^(-n)) 2^m$; if $x in.not L$, then $|A_x| < 2^(-n) 2^m$.

  Set $k := m$ for all sufficiently large $n$ (so $2 <= n$ and $m < 2^n$); handle the finitely many shorter inputs by a lookup table. We claim that
  $
    x in L quad <=> quad exists s_1, dots, s_k in FF_2^m forall u in FF_2^m, or.big_(i = 1)^k (u xor s_i in A_x),
  $
  meaning that $k$ affine translates $A_x xor s_1, dots, A_x xor s_k$ cover the entire hypercube $FF_2^m$.
  + *($x in.not L =>$ no cover exists).* Every translate has size $|A_x xor s_i| = |A_x|$, so
    $
      |union.big_(i = 1)^k (A_x xor s_i)| <= k |A_x| < m dot.c 2^(-n) 2^m < 2^m,
    $
    leaving at least one $u in FF_2^m$ uncovered.
  + *($x in L =>$ a cover exists).* Pick $s_1, dots, s_k <--_R FF_2^m$ independently and uniformly. For any fixed $u in FF_2^m$, the vectors $u xor s_i$ are independent uniform draws in $FF_2^m$, so
    $
      "Pr"_(s_1, dots, s_k)[u in.not union.big_(i = 1)^k (A_x xor s_i)] = (1 - |A_x| / 2^m)^k < (2^(-n))^m = 2^(-n m).
    $
    By the union bound over all $2^m$ vectors $u in FF_2^m$, the probability that *any* $u$ is uncovered is strictly less than $2^m dot.c 2^(-n m) <= 1$ (for $n >= 2$), so a covering tuple $(s_1, dots, s_k)$ exists.

  Since checking $or.big_(i = 1)^k M(x, u xor s_i) = 1$ runs in polynomial time, the characterization places $L in Sigma_2^p$.
]

== Polynomial Identity Testing and Schwartz--Zippel <tcs-u5-sec-pit>

One of the flagship problems in $"coRP"$ with no known polynomial-time deterministic algorithm is *Polynomial Identity Testing* (PIT): given an arithmetic circuit (a DAG of $+$ and $times$ gates) computing a multivariate polynomial $P(x_1, dots, x_n)$ over a finite field, decide whether $P$ is the zero *formal polynomial*. Expanding $P$ symbolically can produce exponentially many monomials. Random evaluation is cheap, but it needs a sufficiently large sampling set. For instance, $x_1^2 + x_1$ is nonzero over $FF_2$ even though it vanishes at both field elements.

#lemma("Schwartz\u{2013}Zippel lemma")[
  Let $FF$ be a field, let $P in FF[x_1, dots, x_n]$ be a nonzero polynomial of total degree $d >= 0$, and let $S subset.eq FF$ be a finite nonempty subset. If $r_1, dots, r_n$ are chosen independently and uniformly at random from $S$, then
  $
    "Pr"[P(r_1, dots, r_n) = 0] <= d / |S|.
  $
] <tcs-u5-lem-schwartz-zippel>

#proof[
  We induct on $n >= 1$. For $n = 1$, a nonzero univariate polynomial of degree $d$ over a field $FF$ has at most $d$ roots (Part IV, Chapter 2), so at most $d$ elements of $S$ make $P(r_1) = 0$, giving probability $<= d / |S|$.

  For $n > 1$, write $P$ as a polynomial in $x_1$ with coefficients in $FF[x_2, dots, x_n]$:
  $
    P(x_1, dots, x_n) = sum_(j = 0)^k x_1^j Q_j(x_2, dots, x_n),
  $
  where $k >= 0$ is the highest power of $x_1$ appearing in $P$, so $Q_k$ is nonzero of total degree at most $d - k$. Let $E$ be the event $Q_k(r_2, dots, r_n) = 0$. By the induction hypothesis on $n - 1$ variables, $"Pr"[E] <= (d - k) / |S|$. Conditioned on $overline(E)$, the specialized univariate polynomial $P(x_1, r_2, dots, r_n)$ is nonzero of degree exactly $k$, so by the base case $"Pr"[P(r_1, dots, r_n) = 0 | overline(E)] <= k / |S|$. By total probability,
  $
    "Pr"[P(r) = 0] <= "Pr"[E] + "Pr"[P(r) = 0 | overline(E)] <= frac(d - k, |S|) + frac(k, |S|) = frac(d, |S|).
  $
]

For PIT over a finite field $FF_q$ in its standard polynomial-basis representation, use a sampling set $S$ of size a power of two with $|S| >= 4 max(1, d)$, so uniform sampling uses a fixed number of bits. If the base field is too small, work in an extension $FF_(q^t)$ large enough to contain $S$; the embedding preserves nonzero formal polynomials. A degree bound $d$ has polynomial bit length (even repeated squaring in a circuit of size $s$ gives degree at most $2^s$), so we need only $O(log q + log(d + 1))$ bits per extension-field element. A polynomial-time capped search for an irreducible polynomial of degree $t$ over $FF_q$ constructs the extension with failure probability at most $1 / 4$, using random monic candidates and polynomial-time irreducibility tests. Accept on construction failure; otherwise accept iff $P$ evaluates to zero. Circuit evaluation uses polynomially many polynomial-time field operations, and @tcs-u5-lem-schwartz-zippel bounds false acceptance on a nonzero polynomial by $1 / 4 + 1 / 4 = 1 / 2$. This puts $"PIT"$ in $"coRP"$.

A classic corollary is Lov#("\u{00E1}")sz's randomized algorithm for testing whether a bipartite graph has a perfect matching (evaluating the Edmonds matrix determinant at random field elements).

== Expander Random Walks and Randomness Recycling <tcs-u5-sec-expander-walks>

Naive error amplification (@tcs-u5-thm-amplification) reduces error from $1 / 3$ to $2^(-k)$ using $O(k m)$ random bits---multiplying the randomness budget by $k$. Using the *spectral expanders* already constructed in #part-ref(<dm-s-chapter>, [Part XII, Chapter 8]), we achieve the *exact same* exponential error decay $2^(-Omega(k))$ using only $m + O(k)$ random bits!

#recall[
  From #part-ref(<dm-s-chapter>, [Part XII, Chapter 8]), a $d$-regular graph $G = (V, E)$ has normalized adjacency operator $A$ with top eigenvalue $lambda_1 = 1$ (constant eigenvector $bold(1)$). It is a *$(d, lambda)$-spectral expander* if $lambda(G) := max_(v perp bold(1), ||v||_2 = 1) ||A v||_2 <= lambda < 1$. Explicit constant-degree families exist for $V = {0, 1}^m$ with $d = O(1)$ and $lambda <= 1 / 10$, where neighbors of any $v in {0, 1}^m$ can be computed in $"poly"(m)$ time.
]

#theorem("Expander random-walk hitting bound")[
  Let $G = (V, E)$ be a $(d, lambda)$-spectral expander, and let $B subset.eq V$ have density $mu := |B| / |V|$. Let $X_0, X_1, dots, X_(k - 1)$ be a random walk with $k >= 1$ visited vertices starting from $X_0 <--_R V$. Write $q := mu + lambda (1 - mu)$. Then
  $
    "Pr"[forall t < k, X_t in B] <= mu q^(k - 1) <= q^k <= (mu + lambda)^k.
  $
] <tcs-u5-thm-expander-walk>

#proof[
  The claim is immediate for $B = emptyset$. Otherwise let $P_B$ be the diagonal projection onto $B$, let $A$ be the normalized adjacency matrix, and set $A_B := P_B A P_B$ and $bold(1)_B := P_B bold(1)$. Restricting the uniform start and every subsequent vertex to $B$ gives
  $
    "Pr"[forall t < k, X_t in B] = frac(1, |V|) chevron.l bold(1)_B, A_B^(k - 1) bold(1)_B chevron.r.
  $
  For a unit vector $v$ supported on $B$, write $v = v^parallel + v^perp$, where $v^parallel$ is its projection onto the unit constant vector $hat(1) = bold(1) / sqrt(|V|)$. By Cauchy--Schwarz on $B$, $||v^parallel||_2^2 = |chevron.l v, hat(1) chevron.r|^2 <= mu$. Since $A$ fixes $v^parallel$ and contracts $v^perp$ by at most $lambda$,
  $
    |chevron.l v, A v chevron.r| <= ||v^parallel||_2^2 + lambda ||v^perp||_2^2 = lambda + (1 - lambda) ||v^parallel||_2^2 <= q.
  $
  Symmetry of $A_B$ gives $||A_B||_2 <= q$ (it vanishes on coordinates outside $B$). Bounding the quadratic form by $||bold(1)_B||_2^2 ||A_B||_2^(k - 1) / |V|$ now gives $mu q^(k - 1)$. Since $mu <= q$, this is at most $q^k$.
]

For an $"RP"$ algorithm with bad set $B$ of density $mu <= 1 / 4$, evaluating the algorithm at the $k$ vertices visited on an explicit $(d, 1 / 4)$-expander and accepting if any evaluation accepts uses only $m + (k - 1) log_2 d = m + O(k)$ random bits (choose a power-of-two degree by adding self-loops and then taking a fixed graph power) yet drives error down to $(1 / 2)^k = 2^(-k)$! A matching Chernoff bound for expander walks (Gillman's theorem) yields the same $m + O(k)$ randomness cost for $"BPP"$.

== Pseudorandom Generators and Hardness versus Randomness <tcs-u5-sec-nw>

Can randomness be eliminated *altogether*? The key bridge is a *pseudorandom generator* (PRG): a deterministic function stretching a short random *seed* of length $ell = O(log n)$ into an $m = "poly"(n)$-bit string that no size-$m$ Boolean circuit can distinguish from uniform.

#definition("Complexity-theoretic pseudorandom generator (PRG)")[
  A function $G : {0, 1}^ell -> {0, 1}^m$ ($ell < m$) is an *$(S, epsilon)$-pseudorandom generator* if for every Boolean circuit $D : {0, 1}^m -> {0, 1}$ of size at most $S$,
  $
    | "Pr"_(s <--_R {0, 1}^ell) [D(G(s)) = 1] - "Pr"_(r <--_R {0, 1}^m) [D(r) = 1] | <= epsilon.
  $
] <tcs-u5-def-prg>

Suppose that for every sufficiently large $m$ there is an $(m^2, 1 / 10)$-PRG $G_m : {0, 1}^ell -> {0, 1}^m$ with $ell = O(log m)$, evaluable uniformly in $"poly"(m)$ time. Then $"BPP" = "P"$: for a fixed verifier $M$ and input $x$ of length $n$, choose $m = "poly"(n)$ large enough for the random-bit budget and so that the acceptance circuit $M(x, dot)$, with unused random bits ignored, has size at most $m^2$. Enumerate all $2^ell = "poly"(n)$ seeds, run $M(x, G_m(s))$, and take the majority. Its acceptance rate differs from the true probability by at most $1 / 10$, separating $>= 2 / 3 - 1 / 10$ from $<= 1 / 3 + 1 / 10$.

#theorem("Nisan\u{2013}Wigderson / Impagliazzo\u{2013}Wigderson (Hardness implies P = BPP)")[
  If there exists a language $L in "E" := "DTIME"(2^(O(n)))$ requiring Boolean circuits of size $2^(Omega(n))$ for all sufficiently large $n$, then $"P" = "BPP"$.
] <tcs-u5-thm-nw>

#proof-sketch[
  *(Step 1: Worst-case to average-case hardness).* Using error-correcting codes (Reed--Muller + Hadamard list decoding, Extended Note 2 @p16-note-coding-theory), Impagliazzo and Wigderson transform a worst-case hard function $f_k : {0, 1}^k -> {0, 1}$ in $"E"$ into a uniformly $2^(O(k))$-time *average-case* hard function $g_k$ that no circuit of size $2^(delta k)$ can approximate with probability $> 1 / 2 + 2^(-delta k)$.
  *(Step 2: Nisan--Wigderson combinatorial design).* Set $k = ceil(C log_2 m)$ for a sufficiently large constant $C$ and choose $a = floor(delta k / 4)$, taking $0 < delta <= 1$. Construct $m$ subsets $S_1, dots, S_m subset.eq {1, dots, ell}$ with $ell = O(k)$, $|S_i| = k$, and $|S_i inter S_j| <= a$ for $i != j$. One can greedily search all $k$-subsets of $D k$ positions for a sufficiently large constant $D$: a uniform candidate has overlap at least $a + 1$ with a fixed previous set with probability at most $2^k D^(-a - 1)$, and the union bound over the previous sets leaves a valid choice. The search takes $2^(O(k)) = "poly"(m)$ time. Define
  $
    G(s) := (g_k(s|_(S_1)), g_k(s|_(S_2)), dots, g_k(s|_(S_m))) in {0, 1}^m.
  $
  *(Step 3: Yao hybrid / next-bit predictor).* A distinguisher of size $m^2$ and advantage greater than $1 / 10$ gives a circuit predicting some $g_k(s|_(S_i))$ from the preceding output bits with advantage at least $1 / (10 m)$ (cf. @tcs-u8-lem-hybrid and @tcs-u5-exer-next-bit). Fix the seed bits outside $S_i$ to retain this advantage by averaging. Each preceding output then depends on at most $a$ free bits and can be implemented by a hardwired truth table. This yields a circuit for $g_k$ of size $O(m^2 + m a 2^a)$ and success at least $1 / 2 + 1 / (10 m)$. Taking $C$ sufficiently large makes the size at most $2^(delta k)$ and the advantage strictly greater than $2^(-delta k)$, a contradiction. See Arora--Barak [4, Theorems 20.6--20.7].
]

#key-idea[
  Randomness amplifies cheaply via Chernoff bounds and even more cheaply via expander random walks ($m + O(k)$ bits). Structurally, $"BPP" subset.eq "P/poly"$ (Adleman) and $"BPP" subset.eq Sigma_2^p inter Pi_2^p$ (Sipser--G#("\u{00E1}")cs--Lautemann). Most profoundly, computational hardness is a *resource*: exponential circuit lower bounds in $"E"$ yield logarithmic-seed PRGs and full derandomization ($"P" = "BPP"$).
]

#reference-note[
  $"BPP"$/$"RP"$/$"ZPP"$, Adleman, Sipser--G#("\u{00E1}")cs--Lautemann, Schwartz--Zippel, expander walks, and Nisan--Wigderson follow Arora--Barak [4, Chapters 7, 20, and 21], Barak [1, Chapters 16 and 18], and Vadhan [10].
]

== Exercises <tcs-u5-sec-exercises>

#exercise("Zero-error equivalence for ZPP \u{25C6}")[
  Prove that $L in "RP" inter "coRP"$ if and only if $L$ is decided by a probabilistic Turing machine that never errs and halts in *expected* polynomial time on every input.
] <tcs-u5-exer-zpp>

#exercise("Base-field evaluation can miss a nonzero polynomial \u{25C6}")[
  Exhibit a nonzero polynomial $P in FF_2[x_1, dots, x_n]$ of degree $2$ that vanishes on every point of $FF_2^n$, and explain why this does not contradict @tcs-u5-lem-schwartz-zippel.
] <tcs-u5-exer-sz-field>

#exercise("Pairwise independence and derandomized Max-Cut \u{25C6}")[
  Show that a uniformly random $2$-coloring of $V(G)$ cuts at least $|E(G)| / 2$ edges in expectation using only *pairwise independent* vertex colors. Deduce a deterministic polynomial-time algorithm finding a cut of size $>= |E(G)| / 2$ by enumerating a pairwise-independent sample space of size $O(|V|)$ (or by the method of conditional expectations).
] <tcs-u5-exer-pairwise-maxcut>

#exercise("Yao's next-bit test")[
  Prove that if $G : {0, 1}^ell -> {0, 1}^m$ is not an $(S, epsilon)$-PRG, then there exists an index $i in {1, dots, m}$ and a circuit $P$ of size $S + O(1)$ predicting the $i$-th output bit $G(s)_i$ from the prefix $(G(s)_1, dots, G(s)_(i - 1))$ with probability at least $1 / 2 + epsilon / m$.
] <tcs-u5-exer-next-bit>

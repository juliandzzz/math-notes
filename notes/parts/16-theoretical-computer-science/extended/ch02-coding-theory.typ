#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Error-Correcting Codes and Shannon Channel Coding <p16-note-coding-theory>

Part XI Extended Note 3 (#part-ref(<p11-note-info-geom>, [Information Theory and Information Geometry])) introduced Shannon entropy $H(X)$ and KL divergence $D_("KL")$, stopping before *coding theory*. Error-correcting codes bridge information theory, finite-field algebra, and complexity theory: they enable reliable communication over noisy channels at Shannon capacity, underlie worst-case to average-case hardness amplification (@tcs-u5-thm-nw), and power probabilistically checkable proofs (@tcs-u6-thm-pcp).

== Linear Codes and Classical Rate--Distance Bounds <p16-ct-sec-bounds>

#definition("Error-correcting code and linear [n, k, d]_q code")[
  A *$q$-ary block code* of length $n >= 1$ over an alphabet $Sigma$ ($|Sigma| = q >= 2$) is a nonempty subset $C subset.eq Sigma^n$. Its *rate* is $R := (log_q |C|) / n$. If $|C| >= 2$, define its *minimum distance* $d := min_(u != v in C) Delta(u, v)$ and its *relative distance* $delta := d / n$, where $Delta(u, v) := |{ i in [n] | u_i != v_i }|$ is the *Hamming distance*. A singleton satisfies any pairwise minimum-distance requirement vacuously.
  When $Sigma = FF_q$ is a finite field and $C subset.eq FF_q^n$ is a $k$-dimensional subspace with $k >= 1$, it is an *$[n, k, d]_q$ linear code*: it is the row space of a $k times n$ *generator matrix* $G$, or equivalently the kernel of an $(n - k) times n$ *parity-check matrix* $H$, and its minimum distance equals its minimum nonzero Hamming weight $min_(c in C without {0}) "wt"(c)$.
] <p16-ct-def-code>

A code of minimum distance $d$ uniquely *detects* up to $d - 1$ symbol errors and uniquely *corrects* up to $floor((d - 1) / 2)$ worst-case errors (since Hamming balls of radius $t = floor((d - 1) / 2)$ around distinct codewords are disjoint).

#theorem("Singleton, Hamming (sphere-packing), and Gilbert\u{2013}Varshamov bounds")[
  Let $C subset.eq Sigma^n$ be a $q$-ary code of size $M = |C|$ and minimum distance $d$, and let $"Vol"_q(n, r) := sum_(j=0)^r binom(n, j) (q - 1)^j$ be the volume of a Hamming ball of radius $r$.
  + *(Singleton bound)* $M <= q^(n - d + 1)$ (for linear $[n, k, d]_q$ codes, $k + d <= n + 1$, or $R + delta <= 1 + 1 / n$).
  + *(Hamming / sphere-packing bound)* $M dot.c "Vol"_q(n, floor((d - 1) / 2)) <= q^n$.
  + *(Gilbert--Varshamov existence bound)* For $1 <= d <= n$, there exists a $q$-ary code whose pairwise distances are at least $d$ and whose size satisfies $M >= q^n / "Vol"_q(n, d - 1)$. For prime-power $q$ the code may be chosen linear over $FF_q$. Over $FF_2$, asymptotically $R >= 1 - H_2(delta) - o(1)$ for $delta in (0, 1 / 2)$.
] <p16-ct-thm-bounds>

#proof[
  *(Singleton).* Projecting $C$ onto its first $n - d + 1$ coordinates must be injective: if two distinct codewords agreed on $n - d + 1$ coordinates, they would differ in at most $d - 1$ coordinates, contradicting minimum distance $d$. Hence $M <= q^(n - d + 1)$.
  *(Hamming).* The $M$ Hamming balls $B(c, floor((d - 1) / 2))$ ($c in C$) are pairwise disjoint subsets of $Sigma^n$, giving $M dot.c "Vol"_q(n, floor((d - 1) / 2)) <= |Sigma^n| = q^n$.
  *(Gilbert--Varshamov).* Greedily add words at distance $>= d$ from those already selected until no such word remains. The radius-$(d - 1)$ balls then cover all of $Sigma^n$, proving the size bound. For the linear case with $d >= 2$, set $V := "Vol"_q(n, d - 1)$ and $r := floor(log_q V)$. Construct an $r times n$ parity-check matrix one column at a time, avoiding combinations of at most $d - 2$ earlier columns with nonzero coefficients (including the empty combination). At any step at most $"Vol"_q(n - 1, d - 2) <= V / q < q^r$ choices are forbidden, where the first inequality follows from Pascal's identity. Thus no set of at most $d - 1$ columns is linearly dependent, and the kernel has size at least $q^(n - r) >= q^n / V$. For $d = 1$, take the full space. The binary rate bound follows from $"Vol"_2(n, floor(delta n)) <= 2^(n H_2(delta))$.
]

== Reed--Solomon Codes, List Decoding, and Expander Codes <p16-ct-sec-rs-expander>

#example("Reed\u{2013}Solomon codes achieve the Singleton bound")[
  For $1 <= k <= n <= q$, choose $n$ distinct evaluation points $alpha_1, dots, alpha_n in FF_q$. The *Reed--Solomon code* $"RS"_(FF_q)[n, k]$ encodes a message $(m_0, dots, m_(k - 1)) in FF_q^k$ as the evaluation vector $(P(alpha_1), dots, P(alpha_n))$ of the degree-$<= k - 1$ polynomial $P(X) = sum_(j=0)^(k - 1) m_j X^j$. Because a nonzero polynomial of degree at most $k - 1$ has at most $k - 1$ roots over $FF_q$, every nonzero codeword has weight at least $n - (k - 1) = n - k + 1$, achieving the Singleton bound *with equality* ($d = n - k + 1$, an MDS code)!
] <p16-ct-ex-rs>

Reed--Solomon codes admit polynomial-time unique decoding up to $(d - 1) / 2 = (n - k) / 2$ errors (Welch--Berlekamp algorithm: for $t <= floor((n - k) / 2)$ errors, solve $N(alpha_i) = r_i E(alpha_i)$ with $deg E <= t$, $deg N <= k + t - 1$, and $E$ nonzero; then $N - E P$ has at least $n - t$ roots and degree less than $n - t$, so $P = N / E$). Allowing the decoder to output a *small list* of candidate codewords breaks through the $d / 2$ barrier all the way to the *Johnson bound* $n - sqrt(k n)$ (Guruswami--Sudan list decoding, using higher-multiplicity bivariate interpolation)---crucial for worst-case to average-case reductions in @tcs-u5-thm-nw.

Over the *binary* alphabet ($q = 2$), Reed--Solomon codes require $q >= n$; to obtain binary codes with constant rate $R > 0$, constant relative distance $delta > 0$, *and* linear-time decoding, Sipser and Spielman leveraged #part-ref(<dm-s-chapter>, [Part XII, Chapter 8])'s bipartite expander graphs: in a graph with constant degrees on both sides, let the $n$ left vertices represent codeword bits and $m < n$ right vertices represent parity checks ($H x = 0$). Whenever every left set $S$ of size $<= alpha n$ has neighborhood $|N(S)| > (3 / 4) d_L |S|$, every nonzero codeword has weight $> alpha n$ (giving constant relative distance $delta >= alpha$) and a simple *greedy bit-flip* algorithm reduces the number of unsatisfied checks at every step, decoding a constant fraction of errors in $O(n)$ time!

== Shannon's Noisy-Channel Coding Theorem <p16-ct-sec-shannon>

Whereas Hamming distance protects against *worst-case adversarial* errors (allowing positive rate only for $delta < 1 / 2$ over $FF_2$, and unique decoding only for $p < 1 / 4$), Claude Shannon showed in 1948 that against *random* noise---specifically the *Binary Symmetric Channel* $"BSC"_p$ flipping each bit independently with probability $p in (0, 1 / 2)$---reliable communication is possible all the way up to rate $C("BSC"_p) = 1 - H_2(p)$; in particular, positive rates are possible for every $p < 1 / 2$.

#theorem("Shannon's coding theorem for the Binary Symmetric Channel")[
  Let $p in (0, 1 / 2)$ and $H_2(p) := - p log_2 p - (1 - p) log_2(1 - p)$ be the binary entropy (#part-ref(<p11-note-info-geom>, [Part XI, Extended Note 3])).
  + *(Achievability)* For every $epsilon > 0$ and rate $0 <= R < 1 - H_2(p) - epsilon$, there exists a sequence of codes $C_n subset.eq {0, 1}^n$ of size $2^(floor(R n))$ and a decoder whose average block error probability over $"BSC"_p$ tends to $0$ exponentially fast as $n -> infinity$.
  + *(Converse)* For every rate $R > 1 - H_2(p)$, every sequence of codes of rate $R$ has average block error probability bounded away from $0$ (indeed tending to $1$) as $n -> infinity$.
] <p16-ct-thm-shannon-bsc>

#proof[
  *(Achievability via random coding).* Draw $M = 2^(floor(R n))$ codewords $c_1, dots, c_M <--_R {0, 1}^n$ uniformly without replacement. On receiving $y = c_i xor e$ ($e_j tilde "Bernoulli"(p)$ i.i.d.), the *typical-ball decoder* outputs the unique $c_k$ inside the Hamming ball $B(y, (p + delta) n)$ (choosing $delta > 0$ small enough that $H_2(p + delta) < 1 - R - epsilon / 2$), or fails if zero or more than one codeword lies in $B(y, (p + delta) n)$.
  + By Hoeffding's inequality (#part-ref(<ps-u1-unit>, [Part XI, Chapter 1])), the true codeword $c_i$ falls outside $B(y, (p + delta) n)$ with probability $"Pr"["wt"(e) > (p + delta) n] <= exp(- 2 delta^2 n)$.
  + For each $k != i$, conditioned on $c_i$ and the channel noise, $c_k$ is uniform on ${0, 1}^n without {c_i}$. The chance that it belongs to the ball is at most $"Vol"_2(n, floor((p + delta) n)) / (2^n - 1)$. A union bound over the $M - 1$ competitors gives probability at most $2 dot.c 2^(- epsilon n / 2)$.
  Hence the average error probability over random codes decays exponentially, so at least one deterministic code $C_n$ achieves exponentially small error probability.

  *(Strong converse via typical noise.)* For any $eta > 0$, with probability tending to $1$ the noise vector $E$ lies in a set $T$ on which $"Pr"[E = e] <= 2^(-n (H_2(p) - eta))$: this follows from concentration of $"wt"(E) / n$ about $p$ and the formula for the probability of an individual noise vector. Write $D_i$ for the decoder's disjoint decision regions for the $M$ equiprobable messages. The probability of correct decoding with noise in $T$ is at most
  $
    frac(1, M) sum_(i=1)^M |D_i| dot.c 2^(-n (H_2(p) - eta)) <= frac(2^n, M) dot.c 2^(-n (H_2(p) - eta)).
  $
  For $R > 1 - H_2(p)$, choose $eta < R - (1 - H_2(p))$. This bound and the probability of noise outside $T$ both tend to zero, so the error tends to one.
]

#reference-note[
  Linear codes, classical bounds, Reed--Solomon, list decoding, expander codes, and Shannon channel coding follow Guruswami--Rudra--Sudan, *Essential Coding Theory* [16, Chapters 1--6, 11--13] and Cover--Thomas (Chapter 7).
]

== Exercises <p16-ct-sec-exercises>

#exercise("Hamming [7, 4, 3] code is perfect")[
  Let $H$ be the $3 times 7$ matrix over $FF_2$ whose columns are all $7$ nonzero vectors of $FF_2^3$. Prove that $C = ker(H)$ is a $[7, 4, 3]_2$ linear code achieving the Hamming sphere-packing bound (@p16-ct-thm-bounds) with equality, and describe its syndrome decoder correcting any single bit flip.
] <p16-ct-exer-hamming74>

#exercise("Hadamard code and local decodability")[
  The *Hadamard code* maps $x in FF_2^k$ to the length-$2^k$ vector $(chevron.l x, a chevron.r)_(a in FF_2^k)$. Prove that its relative distance is $1 / 2$ and that any single message coordinate $x_i$ can be recovered with probability $>= 1 - 2 delta$ from *only $2$ random queries* to a $delta$-corrupted codeword (using $chevron.l x, a chevron.r xor chevron.l x, a xor e_i chevron.r = x_i$).
] <p16-ct-exer-hadamard-ldc>

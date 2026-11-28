#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note

= Free Probability, Weingarten Calculus, Tensor Networks, and Quantum Error Correction <p11-note-free-prob-tensors>

Part XI Extended Note 4 (#part-ref(<p11-note-high-dim-prob>, [High-Dimensional Probability and Random Matrices])) derived Wigner's semicircle law by counting closed walks on trees, while Extended Note 5 (#part-ref(<p11-note-qft-rg-super>, [Euclidean QFT and Wick's Theorem])) organized Gaussian moments via Wick pairings. In the large-$N$ limit of non-commuting random matrices, planar combinatorics elevates into Voiculescu's *free probability theory*---a non-commutative probability calculus governed by the lattice of non-crossing partitions. Averaging over Haar-random unitaries in $U(N)$ via Schur--Weyl duality yields the *Weingarten calculus*, which governs both asymptotic freeness and typical bipartite entanglement (Page's theorem). The same graphical contraction algebra organizes many-body quantum states as *tensor networks* (MPS, PEPS, MERA, and holographic HaPPY codes), culminating in *stabilizer quantum error correction* and *algebraic entanglement wedge reconstruction*, which directly interfaces with Part VI's Tomita--Takesaki modular theory (#part-ref(<p6-note-modular-qinfo>, [Part VI, Extended Note 9])).

== Voiculescu's Free Probability and Large-$N$ Random Matrices <p11-fwt-sec-free-prob>

Classical probability models random variables as measurable functions on a sample space, forming a commutative algebra. Replacing commutativity by a non-commutative operator algebra equipped with a distinguished expectation functional produces non-commutative probability.

#definition("Non-commutative *-probability space and free independence")[
  A *$*$-probability space* $(cal(A), phi)$ consists of a unital complex $*$-algebra $cal(A)$ and a linear *state* $phi : cal(A) -> CC$ satisfying $phi(1) = 1$ and $phi(a^* a) >= 0$ for all $a in cal(A)$. It is *tracial* if $phi(a b) = phi(b a)$ for all $a, b in cal(A)$.

  Unital subalgebras $(cal(A)_i)_(i in I)$ of $cal(A)$ are *freely independent* (or *free*) if for every $m >= 1$, every tuple of indices $i_1, dots.c, i_m in I$ with $i_1 != i_2 != dots.c != i_m$ (adjacent indices distinct), and every $a_r in cal(A)_(i_r)$ satisfying $phi(a_r) = 0$, one has
  $ phi(a_1 a_2 dots.c a_m) = 0. $
  Elements $a_1, dots.c, a_k in cal(A)$ are *free* if the unital $*$-subalgebras they generate are freely independent.
] <p11-fwt-def-free-prob>

Like classical independence (#part-ref(<ps-u1-def-independence>, [Part XI Core Chapter 1])), freeness provides a universal rule for computing all mixed moments from marginal moments, yet the rule is genuinely non-commutative. For free $a, b$, writing $a = tilde(a) + phi(a)$ and $b = tilde(b) + phi(b)$ with centered $tilde(a), tilde(b)$ gives $phi(a b) = phi(a) phi(b)$ as in the classical case, whereas the alternating fourth moment splits differently:
$ phi(a b a b) = phi(a^2) phi(b)^2 + phi(a)^2 phi(b^2) - phi(a)^2 phi(b)^2. $
In particular, if $phi(a) = phi(b) = 0$, then classically $EE[a b a b] = EE[a^2] EE[b^2]$, whereas freely $phi(a b a b) = 0$. The combinatorial structure organizing all such identities is the lattice of non-crossing partitions.

#definition("Non-crossing partitions and Speicher's free cumulants")[
  A partition $pi = {V_1, dots.c, V_r}$ of $[n] := {1, dots.c, n}$ is *non-crossing* ($pi in "NC"(n)$) if there do not exist $1 <= p_1 < q_1 < p_2 < q_2 <= n$ with $p_1, p_2$ in one block $V$ and $q_1, q_2$ in a distinct block $W$. Ordered by refinement ($pi <= sigma$ iff every block of $pi$ is contained in a block of $sigma$), $("NC"(n), <=)$ is a finite lattice with minimum $0_n = {{1}, dots.c, {n}}$, maximum $1_n = {[n]}$, and cardinality $|"NC"(n)| = C_n := (1 / (n + 1)) binom(2 n, n)$ (the $n$-th Catalan number).

  Given a $*$-probability space $(cal(A), phi)$, define multiplicative moment functionals $phi_pi(a_1, dots.c, a_n) := product_(V in pi) phi(product_(v in V) a_v)$ (multiplying indices in increasing order within each block $V$). The *free cumulants* are the unique multilinear functionals $kappa_n : cal(A)^n -> CC$ ($n >= 1$) satisfying the *moment--cumulant relation*
  $ phi(a_1 dots.c a_n) = sum_(pi in "NC"(n)) kappa_pi(a_1, dots.c, a_n), quad kappa_pi(a_1, dots.c, a_n) := product_(V in pi) kappa_(|V|)(a_V), $
  where $a_V = (a_(v_1), dots.c, a_(v_s))$ for $V = {v_1 < dots.c < v_s}$. Equivalently, by M#("\u{00F6}")bius inversion on $("NC"(n), <=)$,
  $ kappa_n(a_1, dots.c, a_n) = sum_(pi in "NC"(n)) phi_pi(a_1, dots.c, a_n) dot.c mu_"NC"(pi, 1_n), $
  where $mu_"NC"$ is the M#("\u{00F6}")bius function of $"NC"(n)$, satisfying $mu_"NC"(0_n, 1_n) = (-1)^(n - 1) C_(n - 1)$.
] <p11-fwt-def-nc-cumulants>

#lemma("Non-crossing generating identity and Catalan pairing count")[
  For any $a in cal(A)$ with moments $m_n := phi(a^n)$ ($m_0 = 1$) and free cumulants $kappa_n := kappa_n(a, dots.c, a)$, let $M_a(z) := sum_(n >= 0) m_n z^n$ and $C_a(z) := sum_(n >= 1) kappa_n z^n$. Then as formal power series,
  $ M_a(z) - 1 = C_a(z M_a(z)). $
  Moreover, the number of non-crossing pairings $"NC"_2(2 m)$ of $[2 m]$ equals the Catalan number $C_m = (1 / (m + 1)) binom(2 m, m)$, and $|"NC"(m)| = C_m$.
] <p11-fwt-lem-nc-gen>

#proof[
  In any $pi in "NC"(n)$, let $V = {1 = v_1 < v_2 < dots.c < v_s}$ ($1 <= s <= n$) be the block containing $1$. By the non-crossing property, no other block can connect elements in different gaps between consecutive entries of $V$, so $pi without {V}$ decomposes uniquely into independent non-crossing partitions on the $s$ intervals $(v_1, v_2), dots.c, (v_(s - 1), v_s), (v_s, n]$ of lengths $r_1, dots.c, r_s >= 0$ with $s + r_1 + dots.c + r_s = n$. Summing @p11-fwt-def-nc-cumulants over $pi in "NC"(n)$ yields $m_n = sum_(s = 1)^n kappa_s sum_(r_1 + dots.c + r_s = n - s) m_(r_1) dots.c m_(r_s)$; multiplying by $z^n$ and summing over $n >= 1$ gives $M_a(z) - 1 = sum_(s >= 1) kappa_s (z M_a(z))^s = C_a(z M_a(z))$.
  Taking $kappa_2 = 1$ and $kappa_s = 0$ for $s != 2$ yields $m_(2 m) = |"NC"_2(2 m)|$ and $M(z) = 1 + z^2 M(z)^2$, the Catalan generating equation (equivalently, pairing $1$ with $2 k$ splits $[2 m]$ into two independent non-crossing pairings, giving $a_m = sum_(k = 1)^m a_(k - 1) a_(m - k)$ with $a_0 = 1$, hence $a_m = C_m$). Taking $kappa_s = 1$ for all $s >= 1$ gives $m_m = |"NC"(m)|$ and $M(z) - 1 = z M(z) / (1 - z M(z))$, i.e. $z M(z)^2 - M(z) + 1 = 0$, so $|"NC"(m)| = C_m$.
] <p11-fwt-proof-nc-gen>

#theorem("Speicher's characterization of freeness and R-/S-transforms")[
  Let $(cal(A), phi)$ be a $*$-probability space.
  + *(Vanishing of mixed cumulants)* Unital subalgebras $(cal(A)_i)_(i in I)$ are free if and only if for every $n >= 2$ and every $a_1 in cal(A)_(i_1), dots.c, a_n in cal(A)_(i_n)$, whenever there exist $r, s$ with $i_r != i_s$, we have $kappa_n(a_1, dots.c, a_n) = 0$.
  + *(Additive free convolution and $R$-transform)* For $a in cal(A)$, define the formal Cauchy transform $G_a(z) := sum_(n >= 0) m_n z^(-n - 1)$ and the *$R$-transform* $R_a(w) := sum_(n >= 1) kappa_n w^(n - 1)$. Then $G_a$ and $K_a(w) := R_a(w) + w^(-1)$ are compositional inverses:
    $ G_a(R_a(w) + w^(-1)) = w, quad R_a(G_a(z)) + G_a(z)^(-1) = z. $
    If $a, b in cal(A)$ are free, then $kappa_n(a + b) = kappa_n(a) + kappa_n(b)$ for all $n >= 1$, hence $R_(a + b)(w) = R_a(w) + R_b(w)$.
  + *(Multiplicative free convolution and $S$-transform)* If $phi(a) != 0$, let $psi_a(z) := sum_(n >= 1) m_n z^n$, let $chi_a$ be its formal compositional inverse ($psi_a(chi_a(w)) = w$), and define the *$S$-transform* $S_a(w) := ((1 + w) / w) chi_a(w)$. Then $w S_a(w) = C_a^(-1)(w)$ where $C_a(z) := z R_a(z)$, and if $a, b$ are free with $phi(a), phi(b) != 0$, then $S_(a b)(w) = S_a(w) S_b(w)$.
] <p11-fwt-thm-cumulants-rs>

#proof[
  We deduce the $R$- and $S$-transform identities from @p11-fwt-lem-nc-gen and $R$-additivity from part (1). Setting $zeta = z^(-1)$ and $w = z M_a(z) = G_a(zeta)$ in $M_a(z) - 1 = C_a(z M_a(z))$ gives $zeta w - 1 = C_a(w) = w R_a(w)$, whence $zeta = R_a(w) + w^(-1)$ and $G_a(R_a(w) + w^(-1)) = w$. For $S_a$, substituting $z = chi_a(w)$ into $psi_a(z) = M_a(z) - 1 = C_a(z (1 + psi_a(z)))$ gives $w = C_a(chi_a(w) (1 + w)) = C_a(w S_a(w))$, proving $w S_a(w) = C_a^(-1)(w)$. Finally, if $a, b$ are free, then by multilinearity of $kappa_n$ and part (1), all mixed terms in $kappa_n(a + b, dots.c, a + b)$ vanish, leaving $kappa_n(a + b) = kappa_n(a) + kappa_n(b)$ and hence $R_(a + b) = R_a + R_b$.
] <p11-fwt-proof-rs>

#proof-sketch[
  For part (1), if all mixed cumulants vanish, then for any alternating centered tuple $a_1, dots.c, a_n$ ($i_1 != dots.c != i_n$, $phi(a_r) = 0$) every $pi in "NC"(n)$ possesses an *interval block* $V = {j, dots.c, j + r}$: if $r = 0$ then $kappa_1(a_j) = phi(a_j) = 0$, while if $r >= 1$ then $i_j != i_(j + 1)$ forces $kappa_(|V|)(a_V) = 0$; hence $kappa_pi = 0$ for all $pi$ and $phi(a_1 dots.c a_n) = 0$. For the converse (freeness $=>$ vanishing of mixed cumulants), Speicher's cumulant-of-products formula shows that restricting the non-crossing moment sum to monochromatic partitions defines a functional agreeing with $phi$ on each $cal(A)_i$, respecting multiplication of adjacent same-algebra entries, and vanishing on alternating centered products; since freeness uniquely determines all mixed moments, this functional equals $phi$, and M#("\u{00F6}")bius inversion forces all mixed cumulants to vanish (Nica--Speicher, *Lectures on the Combinatorics of Free Probability*, Thm. 11.16). For $S$-multiplicativity in part (3), the product-entry cumulant formula $kappa_n(a b, dots.c, a b) = sum_(pi in "NC"(n)) kappa_pi(a) kappa_(K(pi))(b)$---where $K : "NC"(n) -> "NC"(n)$ is the *Kreweras complement*---translates into multiplicative convolution on $C_a$ and yields $S_(a b) = S_a S_b$ (Nica--Speicher, Lect. 18).
] <p11-fwt-sketch-speicher>

The vanishing of mixed free cumulants turns the Free Central Limit Theorem into a four-line scaling calculation, replacing the Gaussian limit of classical probability (#part-ref(<ps-u1-thm-clt>, [Part XI Core Chapter 1])) by Wigner's semicircle law (#part-ref(<p11-hdp-thm-wigner>, [Part XI, Extended Note 4])).

#theorem("Free Central Limit Theorem")[
  Let $(a_i)_(i >= 1)$ be freely independent, identically distributed self-adjoint elements in $(cal(A), phi)$ with $phi(a_i) = 0$ and $phi(a_i^2) = sigma^2 > 0$. Set $S_N := N^(-1 / 2) sum_(i = 1)^N a_i$. Then for every $n >= 1$,
  $ lim_(N -> infinity) phi(S_N^n) = integral_(-2 sigma)^(2 sigma) x^n dot.c 1 / (2 pi sigma^2) sqrt(4 sigma^2 - x^2) dif x = cases(sigma^(2 m) C_m & "if" n = 2 m, 0 & "if" n "is odd"). $
] <p11-fwt-thm-free-clt>

#proof[
  By multilinearity of $kappa_n$ and the vanishing of mixed free cumulants (@p11-fwt-thm-cumulants-rs),
  $ kappa_n(S_N, dots.c, S_N) = N^(-n / 2) sum_(i_1, dots.c, i_n = 1)^N kappa_n(a_(i_1), dots.c, a_(i_n)) = N^(-n / 2) sum_(i = 1)^N kappa_n(a_i, dots.c, a_i) = N^(1 - n / 2) kappa_n(a_1). $
  Evaluating as $N -> infinity$: $kappa_1(S_N) = N^(1 / 2) phi(a_1) = 0$, $kappa_2(S_N) = phi(a_1^2) - phi(a_1)^2 = sigma^2$ identically, and for every $n >= 3$, $1 - n / 2 <= -1 / 2 < 0$, so $kappa_n(S_N) -> 0$. Passing to the limit in the finite moment--cumulant sum @p11-fwt-def-nc-cumulants leaves only non-crossing *pairings* $"NC"_2(n)$ (partitions whose every block has size $2$):
  $ lim_(N -> infinity) phi(S_N^n) = sum_(pi in "NC"(n)) product_(V in pi) lim_(N -> infinity) kappa_(|V|)(S_N) = sum_(pi in "NC"_2(n)) sigma^(2 |pi|). $
  For odd $n$, $"NC"_2(n) = emptyset$ and the limit is $0$; for $n = 2 m$, @p11-fwt-lem-nc-gen gives $|"NC"_2(2 m)| = C_m$, so $lim_(N -> infinity) phi(S_N^(2 m)) = sigma^(2 m) C_m$. Equivalently, the limiting $R$-transform is $R(w) = sigma^2 w$, so $G(z)$ solves $sigma^2 G(z)^2 - z G(z) + 1 = 0$, yielding $G(z) = (z - sqrt(z^2 - 4 sigma^2)) / (2 sigma^2)$ (branch with $G(z) ~ z^(-1)$ as $z -> infinity$); Stieltjes inversion $-(1 / pi) lim_(epsilon arrow.b 0) "Im" G(x + i epsilon)$ recovers the semicircle density $(2 pi sigma^2)^(-1) sqrt(4 sigma^2 - x^2) bold(1)_([-2 sigma, 2 sigma])(x)$.
] <p11-fwt-proof-free-clt>

Voiculescu's breakthrough discovery is that free independence is not merely an abstract algebraic axiom: it is the *generic asymptotic law* of independent *unitarily invariant* (such as GUE or Haar-rotated) large-$N$ random matrices (bare classical independence without rotational invariance is insufficient, as commuting deterministic matrices such as $"diag"(I_(N / 2), -I_(N / 2))$ remain classically independent rather than free).

#theorem("Voiculescu's asymptotic freeness and 't Hooft planar expansion")[
  Equip the $*$-algebra $cal(A)_N := L^(infinity-)(Omega, PP) times.o M_N(CC)$ of $N times N$ random matrices with finite moments of all orders with the tracial state $phi_N(A) := EE[(1 / N) op("Tr")(A)]$.
  + *(Independent GUE matrices)* Let $X_N^((1)), dots.c, X_N^((p))$ be independent $N times N$ Gaussian Unitary Ensemble (GUE) matrices, meaning $X_N^((r)) = (X_N^((r)))^*$ whose real coordinates $((X_N^((r)))_(a a))_a$ and $(sqrt(2) "Re"(X_N^((r)))_(a b), sqrt(2) "Im"(X_N^((r)))_(a b))_(a < b)$ are i.i.d. centered real Gaussians of variance $1 / N$ (hence jointly centered Gaussian with covariance $EE[(X_N^((r)))_(a b) (X_N^((s)))_(c d)] = (1 / N) delta_(r s) delta_(a d) delta_(b c)$). Then as $N -> infinity$, $(X_N^((1)), dots.c, X_N^((p)))$ converges in joint non-commutative distribution under $phi_N$ to a family $(s_1, dots.c, s_p)$ of freely independent standard semicircular elements ($kappa_2(s_r, s_t) = delta_(r t)$, all other cumulants zero).
  + *(Haar-rotated matrices)* If $A_N, B_N in M_N(CC)$ are deterministic Hermitian matrices with uniformly bounded operator norms whose empirical spectral distributions converge weakly to compactly supported measures $mu_A, mu_B$, and $U_N ~ "Haar"(U(N))$, then $A_N$ and $U_N B_N U_N^*$ are asymptotically free under $phi_N$ as $N -> infinity$; in particular, the *expected* empirical spectral distribution $EE[mu_(A_N + U_N B_N U_N^*)]$ converges weakly to the additive free convolution $mu_A plus.square mu_B$ (sample weak convergence in probability / almost surely follows additionally from $O(N^(-2))$ trace-moment variance decay or concentration of measure on $U(N)$).
] <p11-fwt-thm-asymptotic-freeness>

#proof-sketch[
  We derive part (1) in full via the *'t Hooft double-line genus expansion*; part (2) follows from the large-$N$ Weingarten asymptotics in #part-ref(<p11-fwt-rem-wg-asymp>, [the remark on large-$N$ Weingarten asymptotics]) below (see Voiculescu 1991; Nica--Speicher, Lect. 22--23).

  Write $H_r := sqrt(N) X_N^((r))$ so that the real and imaginary parts of all entries of $(H_1, dots.c, H_p)$ are jointly centered Gaussian with complex covariance $EE[(H_r)_(a b) (H_s)_(c d)] = delta_(r s) delta_(a d) delta_(b c)$. For any word $W = X_N^((r_1)) dots.c X_N^((r_k))$, odd $k$ gives $phi_N(W) = 0$ by Gaussian sign symmetry. For $k = 2 m$, let $gamma := (1 thin 2 thin dots.c thin 2 m) in S_(2 m)$ be the cyclic shift and apply Wick's theorem (#part-ref(<p11-qr-thm-wick>, [Part XI, Extended Note 5])) by multilinearity to the jointly Gaussian real coordinates:
  $ phi_N(X_N^((r_1)) dots.c X_N^((r_(2 m)))) = N^(-m - 1) sum_(i_1, dots.c, i_(2 m) = 1)^N sum_(pi in cal(P)_2(2 m)) product_({a, b} in pi) delta_(r_a, r_b) delta_(i_a, i_(gamma(b))) delta_(i_(gamma(a)), i_b). $
  Viewing each pairing $pi in cal(P)_2(2 m)$ as a fixed-point-free involution in $S_(2 m)$, the Kronecker deltas impose precisely $i_a = i_(gamma(pi(a)))$ for all $a in [2 m]$, meaning the index function $a |-> i_a$ is constant on each cycle of the permutation $gamma pi$. Writing $hash(sigma)$ for the number of cycles of $sigma$, summing over all $i_1, dots.c, i_(2 m)$ gives the exact *'t Hooft topological expansion*:
  $ phi_N(X_N^((r_1)) dots.c X_N^((r_(2 m)))) = sum_(pi in cal(P)_2(2 m)) (product_({a, b} in pi) delta_(r_a, r_b)) N^(hash(gamma pi) - m - 1). $
  Gluing the edges of a single $2 m$-gon according to $pi$ forms a closed orientable ribbon surface with $F = 1$ face, $E = m$ double-line edges, and $V = hash(gamma pi)$ index-loop vertices, whose genus $g(pi) >= 0$ satisfies Euler's formula $V - E + F = hash(gamma pi) - m + 1 = 2 - 2 g(pi)$, hence $N^(hash(gamma pi) - m - 1) = N^(-2 g(pi))$. As $N -> infinity$, every non-planar pairing ($g(pi) >= 1$) is suppressed by at least $N^(-2)$, while the genus-$0$ (planar) pairings are precisely the non-crossing pairings $"NC"_2(2 m)$. Thus $lim_(N -> infinity) phi_N(W) = sum_(pi in "NC"_2(2 m)) product_({a, b} in pi) delta_(r_a, r_b)$, which by @p11-fwt-def-nc-cumulants is the exact joint moment of freely independent standard semicircular elements.
] <p11-fwt-sketch-asymptotic-freeness>

== Haar Integration on $U(N)$ and Weingarten Calculus <p11-fwt-sec-weingarten>

To compute expectations of polynomial functions of a Haar-random unitary matrix $U in U(N)$---as needed for Haar-rotated random matrices, quantum $k$-designs, and random tensor networks---one projects onto the commutant of $U^(times.o k)$ via Schur--Weyl duality.

#theorem("Schur\u{2013}Weyl duality on tensor powers")[
  Let $V = CC^N$ and $k >= 1$. Define commuting representations of $U(N)$ and $S_k$ on $V^(times.o k)$ by $rho(U) := U^(times.o k)$ and
  $ P_sigma (e_(i_1) times.o dots.c times.o e_(i_k)) := e_(i_(sigma^(-1)(1))) times.o dots.c times.o e_(i_(sigma^(-1)(k))) quad (sigma in S_k). $
  Then the subalgebras $cal(A) := "span"{U^(times.o k) : U in U(N)}$ and $cal(B) := "span"{P_sigma : sigma in S_k}$ of $"End"(V^(times.o k))$ are mutual commutants: $cal(A)' = cal(B)$ and $cal(B)' = cal(A)$. Moreover, as a $U(N) times S_k$-module,
  $ (CC^N)^(times.o k) tilde.equiv plus.o.big_(lambda tack.r k, thin ell(lambda) <= N) W_lambda times.o S^lambda, $
  where $lambda$ ranges over partitions of $k$ into at most $N$ parts, $W_lambda$ are pairwise non-isomorphic irreducible $U(N)$-modules, and $S^lambda$ are pairwise non-isomorphic irreducible $S_k$-modules.
] <p11-fwt-thm-schur-weyl>

#proof-sketch[
  We prove the double-commutant assertion $cal(A)' = cal(B)$ and $cal(B)' = cal(A)$ in full; the explicit partition indexing of the irreducible summands is cited from Goodman--Wallach (*Symmetry, Representations, and Invariants*, Ch. 9). Under $"End"(V^(times.o k)) tilde.equiv "End"(V)^(times.o k)$, an operator commutes with all $P_sigma$ iff it lies in the symmetric subspace $"Sym"^k("End"(V))$, which over $CC$ is spanned by pure tensor powers $A^(times.o k)$ ($A in M_N(CC)$) via polarization: $sum_(sigma in S_k) A_(sigma(1)) times.o dots.c times.o A_(sigma(k)) = sum_(T subset.eq [k]) (-1)^(k - |T|) (sum_(j in T) A_j)^(times.o k)$. Now pick a real basis $H_1, dots.c, H_(N^2)$ of Hermitian $N times N$ matrices (so every $X in M_N(CC)$ writes uniquely as $X = i sum_(j = 1)^(N^2) z_j H_j$ with $z_j in CC$). Any holomorphic polynomial $p$ on $M_N(CC)$ vanishing on $U(N)$ satisfies $f(z_1, dots.c, z_(N^2)) := p(exp(i sum_(j = 1)^(N^2) z_j H_j)) = 0$ for all $(z_1, dots.c, z_(N^2)) in RR^(N^2)$; applying the one-variable identity theorem successively in $z_1, dots.c, z_(N^2)$ gives $f equiv 0$ on $CC^(N^2)$, so $p$ vanishes on $exp(M_N(CC)) = "GL"_N(CC)$ and by density on all of $M_N(CC)$. Thus $cal(A) = "span"{A^(times.o k) : A in M_N(CC)} = cal(B)'$. Because $cal(B)$ is a finite-dimensional unital $*$-subalgebra of $"End"(V^(times.o k))$ (with $P_sigma^* = P_(sigma^(-1))$), the von Neumann bicommutant theorem (#part-ref(<co4-xg-thm-bicommutant>, [Part VI, Extended Note 6])) yields $cal(A)' = cal(B)'' = cal(B)$. Complete reducibility (#part-ref(<co4-u5-thm-maschke>, [Maschke's theorem])) and #part-ref(<co4-u5-prop-schur>, [Schur's lemma]) then yield a multiplicity-free decomposition $plus.o.big_lambda W_lambda times.o S^lambda$.
] <p11-fwt-sketch-schur-weyl>

#theorem("Collins\u{2013}\u{015A}niady Weingarten formula")[
  Let $mu_"Haar"$ be the normalized Haar probability measure on $U(N)$ (#part-ref(<p7-aha-thm-peter-weyl>, [Part VII, Extended Note 4])), and define the $k$-fold *twirling channel* $Phi_k : "End"((CC^N)^(times.o k)) -> "End"((CC^N)^(times.o k))$ by
  $ Phi_k(X) := integral_(U(N)) U^(times.o k) X (U^*)^(times.o k) dif mu_"Haar"(U). $
  Let $G$ be the $k! times k!$ Gram matrix $G_(tau, sigma) := op("Tr")(P_tau^* P_sigma) = N^(hash(tau^(-1) sigma))$, let $G^+$ be its Moore--Penrose pseudoinverse ($G^+ = G^(-1)$ whenever $N >= k$), and define the *Weingarten function* $"Wg"(N, pi) := (G^+)_(e, pi)$ for $pi in S_k$. Then:
  + For every $X in "End"((CC^N)^(times.o k))$, $Phi_k(X) = sum_(sigma, tau in S_k) "Wg"(N, sigma^(-1) tau) op("Tr")(P_tau^* X) P_sigma$.
  + Writing $overline(U)_(i' j') = (U^*)_(j' i')$ for the entrywise complex conjugate of $U_(i' j')$,
    $ EE_(U ~ "Haar")[U_(i_1 j_1) dots.c U_(i_k j_k) overline(U)_(i'_1 j'_1) dots.c overline(U)_(i'_k j'_k)] = sum_(sigma, tau in S_k) (product_(r = 1)^k delta_(i_r, i'_(sigma(r))) delta_(j_r, j'_(tau(r)))) "Wg"(N, sigma tau^(-1)). $
  + Explicitly in terms of irreducible $S_k$-characters $chi^lambda$,
    $ "Wg"(N, pi) = 1 / (k!)^2 sum_(lambda tack.r k, thin ell(lambda) <= N) ((dim S^lambda)^2 / (dim W_lambda)) chi^lambda(pi). $
] <p11-fwt-thm-weingarten>

#proof[
  By left and right invariance of Haar measure, $Phi_k(X)$ commutes with $U^(times.o k)$ for all $U in U(N)$, so @p11-fwt-thm-schur-weyl implies $Phi_k(X) in cal(A)' = cal(B) = "span"{P_sigma : sigma in S_k}$. Write $Phi_k(X) = sum_(sigma in S_k) c_sigma(X) P_sigma$. Because each $P_tau$ commutes with $U^(times.o k)$, cyclicity of trace gives
  $ op("Tr")(P_tau^* Phi_k(X)) = integral_(U(N)) op("Tr")((U^*)^(times.o k) P_tau^* U^(times.o k) X) dif mu_"Haar"(U) = op("Tr")(P_tau^* X) quad (tau in S_k). $
  Expanding $Phi_k(X)$ yields the consistent linear system $sum_(sigma in S_k) G_(tau, sigma) c_sigma(X) = op("Tr")(P_tau^* X)$, where $G_(tau, sigma) = op("Tr")(P_tau^* P_sigma) = op("Tr")(P_(tau^(-1) sigma)) = N^(hash(tau^(-1) sigma))$. When $N >= k$, the operators ${P_sigma}_(sigma in S_k)$ are linearly independent: applying $sum_(sigma in S_k) c_sigma P_sigma = 0$ to $e_1 times.o dots.c times.o e_k$ gives a linear combination of the $k!$ distinct orthonormal basis vectors $e_(sigma^(-1)(1)) times.o dots.c times.o e_(sigma^(-1)(k))$, forcing every $c_sigma = 0$ and making $G$ strictly positive definite (for $k > N$, the alternating sum $sum_(sigma in S_k) op("sgn")(sigma) P_sigma$ vanishes identically by pigeonhole, so $G$ is singular). Since the right-hand side lies in the column space of $G$ for all $N, k$, the minimum-norm solution $c_sigma(X) = sum_tau (G^+)_(sigma, tau) op("Tr")(P_tau^* X)$ satisfies $G c = b$ (uniquely for $N >= k$). Left-invariance $G_(rho tau, rho sigma) = G_(tau, sigma)$ passes to $G^+$, giving $(G^+)_(sigma, tau) = (G^+)_(e, sigma^(-1) tau) = "Wg"(N, sigma^(-1) tau)$ and proving (1).

  For (2), take $X = |e_(j_1) dots.c e_(j_k) chevron.r chevron.l e_(j'_1) dots.c e_(j'_k)|$ and evaluate $chevron.l e_(i_1) dots.c e_(i_k) | Phi_k(X) | e_(i'_1) dots.c e_(i'_k) chevron.r$. The left-hand side is $EE[product_r U_(i_r j_r) overline(U)_(i'_r j'_r)]$, while $chevron.l e_i | P_sigma | e_(i') chevron.r = product_r delta_(i_r, i'_(sigma^(-1)(r)))$ and $op("Tr")(P_tau^* X) = chevron.l e_(j') | P_(tau^(-1)) | e_j chevron.r = product_r delta_(j_r, j'_(tau^(-1)(r)))$. Relabeling $(sigma, tau) |-> (sigma^(-1), tau^(-1))$ produces $product_r delta_(i_r, i'_(sigma(r))) delta_(j_r, j'_(tau(r))) "Wg"(N, sigma tau^(-1))$.

  For (3), in the group algebra $CC[S_k]$ the central idempotents $e_lambda := ((dim S^lambda) / k!) sum_(pi in S_k) chi^lambda(pi) pi$ satisfy $e_lambda e_mu = delta_(lambda mu) e_lambda$. By @p11-fwt-thm-schur-weyl, $op("Tr")(P_pi) = sum_(ell(lambda) <= N) (dim W_lambda) chi^lambda(pi)$, so the Gram element is $sum_pi op("Tr")(P_pi) pi = sum_(ell(lambda) <= N) (k! thin (dim W_lambda) / (dim S^lambda)) e_lambda$. Inverting on the support ${ell(lambda) <= N}$ gives $sum_pi "Wg"(N, pi) pi = sum_(ell(lambda) <= N) ((dim S^lambda) / (k! thin dim W_lambda)) e_lambda$, and extracting the coefficient of $pi$ yields (3).
] <p11-fwt-proof-weingarten>

#remark("Large-N Weingarten asymptotics and free cumulants")[
  As $N -> infinity$ with $k$ fixed, the Weingarten function satisfies the Collins asymptotic law
  $ "Wg"(N, pi) = N^(-2 k + hash(pi)) (product_(j = 1)^(hash(pi)) (-1)^(c_j - 1) C_(c_j - 1)) (1 + O(N^(-2))), $
  where $c_1, dots.c, c_(hash(pi))$ are the cycle lengths of $pi$. In $S_k$ ordered by absolute Cayley length $|sigma| := k - hash(sigma)$, the interval $[e, pi]$ is isomorphic to $product_(j = 1)^(hash(pi)) "NC"(c_j)$, so $product_j (-1)^(c_j - 1) C_(c_j - 1)$ is the M#("\u{00F6}")bius function $mu_(S_k)(e, pi)$ on this interval (coinciding with $mu_"NC"(0_k, "cycles"(pi))$ from @p11-fwt-def-nc-cumulants whenever the cycle supports of $pi$ form a non-crossing partition of $[k]$). This structure drives Voiculescu's asymptotic freeness for Haar-rotated matrices (@p11-fwt-thm-asymptotic-freeness).
] <p11-fwt-rem-wg-asymp>

#proposition("Exact k = 1 and k = 2 Weingarten formulas from unitarity")[
  For $U ~ "Haar"(U(N))$:
  + *($k = 1$)* $"Wg"(N, e) = 1 / N$, and $EE[U_(i j) overline(U)_(i' j')] = (1 / N) delta_(i i') delta_(j j')$.
  + *($k = 2$, $N >= 2$)* $"Wg"(N, e) = 1 / (N^2 - 1)$ and $"Wg"(N, (1 thin 2)) = -1 / (N (N^2 - 1))$, so
    $
      EE[U_(i_1 j_1) U_(i_2 j_2) overline(U)_(i'_1 j'_1) overline(U)_(i'_2 j'_2)] = 1 / (N^2 - 1) (delta_(i_1 i'_1) delta_(i_2 i'_2) delta_(j_1 j'_1) delta_(j_2 j'_2) + delta_(i_1 i'_2) delta_(i_2 i'_1) delta_(j_1 j'_2) delta_(j_2 j'_1))
      - 1 / (N (N^2 - 1)) (delta_(i_1 i'_1) delta_(i_2 i'_2) delta_(j_1 j'_2) delta_(j_2 j'_1) + delta_(i_1 i'_2) delta_(i_2 i'_1) delta_(j_1 j'_1) delta_(j_2 j'_2)).
    $
] <p11-fwt-prop-wg-k1-k2>

#proof[
  For $k = 1$, replacing $U |-> D_1 U D_2$ with diagonal phase matrices forces $EE[U_(i j) overline(U)_(i' j')] = 0$ unless $i = i'$ and $j = j'$, while left/right multiplication by permutation matrices makes $c := EE[|U_(i j)|^2]$ independent of $(i, j)$. Summing over $j = 1, dots.c, N$ and using unitarity $sum_j |U_(i j)|^2 = 1$ yields $N c = 1$, hence $c = 1 / N$.

  For $k = 2$ with $N >= 2$, let $I = P_e$ and $F = P_((1 thin 2))$ be the identity and swap operators on $CC^N times.o CC^N$ ($F^2 = I$, $op("Tr")(I) = N^2$, $op("Tr")(F) = N$). Because $Phi_2$ is the Hilbert--Schmidt orthogonal projection onto $"span"{I, F}$ (@p11-fwt-thm-schur-weyl), $Phi_2(X)$ depends linearly on $X$ solely through $(op("Tr")(X), op("Tr")(F X))$:
  $ Phi_2(X) = (a op("Tr")(X) + b op("Tr")(F X)) I + (c op("Tr")(X) + d op("Tr")(F X)) F. $
  By unitarity ($U^* = U^(-1)$) and $[U^(times.o 2), F] = 0$, we have both $Phi_2(I) = I$ and $Phi_2(F) = F$ (equivalently, $Phi_2(F X) = F Phi_2(X)$ forces $c = b$ and $d = a$). Evaluating the ansatz at $X = I$ and $X = F$ and using linear independence of $I$ and $F$ for $N >= 2$ gives $mat(a, b; c, d) mat(N^2, N; N, N^2) = I_2$. Inverting $mat(N^2, N; N, N^2)$ directly yields $a = d = 1 / (N^2 - 1)$ and $b = c = -1 / (N (N^2 - 1))$. Taking matrix elements at $X = |e_(j_1) e_(j_2) chevron.r chevron.l e_(j'_1) e_(j'_2)|$ produces the stated four-term entrywise formula.
] <p11-fwt-proof-wg-k1-k2>

An immediate physical payoff of the $k = 2$ Weingarten formula is the discovery that a typical pure quantum state of a large bipartite system is nearly maximally entangled.

#theorem("Haar 2-design purity and Page's entanglement entropy theorem")[
  Let $cal(H) = cal(H)_A times.o cal(H)_B$ with dimensions $d_A <= d_B$ and $N := d_A d_B$. Draw a Haar-random pure state $|psi chevron.r = U |psi_0 chevron.r$ ($U ~ "Haar"(U(N))$) and let $rho_A := op("Tr")_B(|psi chevron.r chevron.l psi|)$ be its reduced density matrix on $cal(H)_A$.
  + *(Exact 2-design purity)* For every ensemble of unitaries forming a *unitary $2$-design* (matching $Phi_2$ of Haar measure),
    $ EE[op("Tr")(rho_A^2)] = (d_A + d_B) / (d_A d_B + 1). $
  + *(Near-maximal entanglement lower bound)* Consequently, the average von Neumann entropy $S(rho_A) := -op("Tr")(rho_A ln rho_A)$ satisfies
    $ EE[S(rho_A)] >= ln((d_A d_B + 1) / (d_A + d_B)) >= ln d_A - d_A / d_B. $
  + *(Page's exact theorem)* For Haar-random $|psi chevron.r$,
    $ EE[S(rho_A)] = sum_(k = d_B + 1)^(d_A d_B) 1 / k - (d_A - 1) / (2 d_B) = ln d_A - d_A / (2 d_B) + O(1 / d_B). $
] <p11-fwt-thm-page>

#proof[
  We prove (1) and (2) completely. Let $rho_(A B) := |psi chevron.r chevron.l psi|$ and write the swap operator on $(cal(H)_A times.o cal(H)_B)^(times.o 2)$ as $F = F_A times.o F_B$. By the *swap trick*,
  $ op("Tr")(rho_A^2) = op("Tr")((F_A times.o I_(B_1 B_2)) (rho_(A B)^(times.o 2))). $
  If $N = 1$ ($d_A = d_B = 1$), then $rho_A = 1$, so $op("Tr")(rho_A^2) = 1 = (1 + 1) / (1 + 1)$ and $S(rho_A) = 0 >= ln 1 - 1$ hold trivially. For $N >= 2$, set $X := |psi_0 chevron.r chevron.l psi_0|^(times.o 2)$, which satisfies $op("Tr")(X) = 1$ and $op("Tr")(F X) = (chevron.l psi_0 | psi_0 chevron.r)^2 = 1$. By @p11-fwt-prop-wg-k1-k2 (equivalently, for any unitary $2$-design),
  $ EE[rho_(A B)^(times.o 2)] = Phi_2(X) = (1 / (N^2 - 1) - 1 / (N (N^2 - 1))) (I + F) = 1 / (N (N + 1)) (I + F), $
  the normalized orthogonal projection onto $"Sym"^2(CC^N)$ (which also equals $1$ at $N = 1$).
  Multiplying by $F_A times.o I_(B_1 B_2)$ and tracing---using $F_A^2 = I_(A_1 A_2)$, $op("Tr")(F_A) = d_A$, $op("Tr")(I_(A_1 A_2)) = d_A^2$, $op("Tr")(F_B) = d_B$, and $op("Tr")(I_(B_1 B_2)) = d_B^2$---gives
  $ EE[op("Tr")(rho_A^2)] = (op("Tr")(F_A) op("Tr")(I_(B_1 B_2)) + op("Tr")(I_(A_1 A_2)) op("Tr")(F_B)) / (d_A d_B (d_A d_B + 1)) = (d_A d_B^2 + d_A^2 d_B) / (d_A d_B (d_A d_B + 1)) = (d_A + d_B) / (d_A d_B + 1). $
  For (2), let $lambda_1, dots.c, lambda_(d_A)$ be the eigenvalues of $rho_A$. Concavity of $ln$ implies $S(rho_A) = -sum_i lambda_i ln lambda_i >= -ln(sum_i lambda_i^2) = -ln op("Tr")(rho_A^2)$ (the R#("\u{00E9}")nyi-$2$ entropy bound). Applying Jensen's inequality to the convex function $x |-> -ln x$ yields
  $ EE[S(rho_A)] >= EE[-ln op("Tr")(rho_A^2)] >= -ln EE[op("Tr")(rho_A^2)] = ln((d_A d_B + 1) / (d_A + d_B)) = ln d_A - ln((1 + d_A / d_B) / (1 + 1 / (d_A d_B))) >= ln d_A - d_A / d_B, $
  using $ln(1 + u) <= u$ for $u >= 0$.
] <p11-fwt-proof-page>

#proof-sketch[
  Part (3) (conjectured by Page 1993; proved by Foong--Kanno 1994 and Sen 1996) integrates $-sum_i lambda_i ln lambda_i$ against the exact Wishart--Laguerre joint density of the eigenvalues of $rho_A$, $p(lambda_1, dots.c, lambda_(d_A)) prop delta(sum_i lambda_i - 1) product_i lambda_i^(d_B - d_A) product_(i < j) (lambda_i - lambda_j)^2$, reducing to the harmonic sum $sum_(k = d_B + 1)^(d_A d_B) k^(-1) - (d_A - 1) / (2 d_B)$.
] <p11-fwt-sketch-page>

#remark("Quantum chaos and eigenstate thermalization")[
  *Haar random-basis benchmark.* Fix a Hermitian $A in M_N(CC)$ with $N >= 2$.
  Set $B = U^* A U$ for Haar $U in U(N)$, $a = op("Tr")(A) / N$,
  $A_0 = A - a I$, and $q = op("Tr")(A_0^2) / N$. Then
  $
            EE[B_(i j)] & = a delta_(i j), \
    EE[|B_(i i) - a|^2] & = q / (N + 1), \
        EE[|B_(i j)|^2] & = N q / (N^2 - 1) quad (i != j).
  $
  The first identity is the one-copy twirl. For the variances, apply the
  two-copy twirl from @p11-fwt-prop-wg-k1-k2 to $A_0 times.o A_0$. Its trace
  is zero and its trace after multiplication by the swap $F$ is $N q$, so
  $ EE[(B - a I)^(times.o 2)] = (N q) / (N^2 - 1) (F - I / N). $
  The matrix element between $e_i times.o e_j$ and $e_j times.o e_i$ gives
  the stated variances. If $q$ stays of order one, the root-mean-square
  fluctuations are of order $N^(-1 / 2)$.

  *Energy eigenstates.* For eigenstates $H |m chevron.r = E_m |m chevron.r$ in an
  energy shell within a fixed symmetry sector, let $A_(m n) = chevron.l m | A | n chevron.r$.
  For suitable few-body observables, the eigenstate thermalization hypothesis
  (ETH) posits (D'Alessio--Kafri--Polkovnikov--Rigol, Sec. 4.2)
  $
    A_(m n) approx A_"mc"(macron(E)) delta_(m n)
    + e^(-S(macron(E)) / 2) f_A(macron(E), omega) R_(m n),
  $
  where $macron(E) = (E_m + E_n) / 2$ and $omega = E_n - E_m$. Here
  $A_"mc"$ is the smooth microcanonical mean, $S$ is the microcanonical
  entropy, $f_A$ is a smooth, observable-dependent envelope, and $R_(m n)$
  parametrizes fluctuations with local mean zero and unit second moment,
  not necessarily independent across indices. A Haar basis can model the
  fluctuation scale in a window with about $e^S$ states and nearly constant
  mean and envelope. But the Haar identities have no energy or frequency
  dependence: they do not show that the eigenvectors of a generic local
  Hamiltonian are Haar or that it obeys ETH. Level correlations and the
  spectral form factor probe eigenvalues, not these eigenvector moments.
] <p11-fwt-rem-eth-haar>

== Tensor Network Algebra: MPS, Area Laws, PEPS, MERA, and Holographic Codes <p11-fwt-sec-tensors>

While Haar-random states obey a *volume law* $S(rho_A) approx |A| ln d$ (@p11-fwt-thm-page), ground states of gapped 1D local Hamiltonians with a unique (or bounded-degeneracy) ground state occupy an exponentially tiny corner of Hilbert space obeying an *entanglement area law* (Hastings 2007; in higher dimensions $d >= 2$, area laws are widely expected for gapped local phases, though no general theorem is known). Tensor networks parameterize this physical corner algebraically.

#definition("Matrix Product State (MPS), canonical gauges, and transfer matrix")[
  On a 1D chain of $L$ sites with local Hilbert space $CC^d$ (orthonormal basis ${|s chevron.r}_(s = 1)^d$), an *open-boundary Matrix Product State (MPS)* of *bond dimension* $D$ is a vector
  $ |psi chevron.r = sum_(s_1, dots.c, s_L = 1)^d A^([1] s_1) A^([2] s_2) dots.c A^([L] s_L) |s_1 dots.c s_L chevron.r, $
  where $A^([j] s) in CC^(D_(j - 1) times D_j)$ with $D_0 = D_L = 1$ and $max_j D_j <= D$. A *uniform periodic MPS* takes $A^([j] s) = A^s in M_D(CC)$ with amplitude $op("Tr")(A^(s_1) dots.c A^(s_L))$.
  + *(Gauge invariance)* Replacing $A^([j] s) |-> G_(j - 1)^(-1) A^([j] s) G_j$ for invertible $G_j in "GL"_(D_j)(CC)$ ($G_0 = G_L = 1$) leaves $|psi chevron.r$ unchanged.
  + *(Canonical gauges)* Site $j$ is *left-canonical* if $sum_(s = 1)^d (A^([j] s))^* A^([j] s) = I_(D_j)$ and *right-canonical* if $sum_(s = 1)^d A^([j] s) (A^([j] s))^* = I_(D_(j - 1))$. A *mixed-canonical* form around bond $(j, j + 1)$ (with compressed bond dimension $r <= D_j$) is left-canonical on sites $<= j$, right-canonical on sites $> j$, and carries a strictly positive diagonal matrix $Lambda = "diag"(lambda_1, dots.c, lambda_r)$ ($lambda_alpha > 0$) on bond $(j, j + 1)$ (or padded with zeros if kept at size $D_j$).
  + *(Transfer matrix)* For a uniform MPS ${A^s}_(s = 1)^d subset.eq M_D(CC)$, the *transfer operator* is the completely positive map $cal(E)(X) := sum_(s = 1)^d A^s X (A^s)^*$ on $M_D(CC)$, represented on $CC^D times.o CC^D$ (under vectorization $"vec"(A X A^*) = (A times.o overline(A)) "vec"(X)$) by the $D^2 times D^2$ *transfer matrix*
    $ E := sum_(s = 1)^d A^s times.o overline(A)^s, quad E_O := sum_(s, t = 1)^d chevron.l s | O | t chevron.r A^t times.o overline(A)^s quad (O in M_d(CC)). $
] <p11-fwt-def-mps>

#proposition("Canonical Schmidt form and 1D entanglement area law for MPS")[
  Let $|psi chevron.r$ be a normalized MPS of bond dimension $D$ on $L$ sites, partitioned into $A = {1, dots.c, j}$ and $B = {j + 1, dots.c, L}$.
  + Every nonzero open-boundary MPS can be brought into mixed-canonical form around $(j, j + 1)$ (with compressed bond dimensions $<= D_m$) via sequential thin QR and LQ sweeps followed by a compact SVD, exposing its exact Schmidt decomposition $|psi chevron.r = sum_(alpha = 1)^r lambda_alpha |phi_alpha^A chevron.r times.o |phi_alpha^B chevron.r$ with Schmidt rank $r <= D_j <= D$ and $lambda_alpha > 0$.
  + Consequently, the reduced density matrix $rho_A = op("Tr")_B(|psi chevron.r chevron.l psi|)$ obeys the *1D entanglement area law*
    $ S(rho_A) <= ln D $
    (and $S(rho_A) <= 2 ln D$ for a contiguous block in a periodic-boundary MPS, independent of $|A|$ and $L$).
] <p11-fwt-prop-mps-area-law>

#proof[
  For (1), sweep left-to-right for $m = 1, dots.c, j$ starting with $q_0 = 1$: reshape $(A^([m] s))_(alpha, beta)$ into a $(d q_(m - 1)) times D_m$ matrix, take its thin QR factorization $A^([m]) = Q^([m]) R_m$ with compressed bond size $q_m := min(d q_(m - 1), D_m) <= D_m$ (so $sum_s (Q^([m] s))^* Q^([m] s) = I_(q_m)$ and $R_m in CC^(q_m times D_m)$), replace $A^([m]) |-> Q^([m])$, and absorb $R_m$ into site $m + 1$ for $m < j$ while retaining $R_j in CC^(q_L times D_j)$ ($q_L := q_j <= D_j$). Symmetrically sweep right-to-left from $L$ down to $j + 1$ using thin LQ factorizations with compressed sizes $tilde(q)_(m - 1) := min(D_(m - 1), d tilde(q)_m) <= D_(m - 1)$, retaining $L_(j + 1) in CC^(D_j times q_R)$ ($q_R := tilde(q)_j <= D_j$). Form the rectangular center matrix $M := R_j L_(j + 1) in CC^(q_L times q_R)$ of rank $r := op("rank")(M) <= min(q_L, q_R) <= D_j$, and take its compact SVD $M = U Lambda V^*$ where $U in CC^(q_L times r)$ ($U^* U = I_r$), $V in CC^(q_R times r)$ ($V^* V = I_r$), and $Lambda = "diag"(lambda_1, dots.c, lambda_r)$ with $lambda_alpha > 0$. Absorbing the isometric factors via $tilde(A)^([j] s) := Q^([j] s) U$ and $tilde(A)^([j + 1] s) := V^* W^([j + 1] s)$ preserves left- and right-canonicity on the compressed rank-$r$ bond.

  For $alpha = 1, dots.c, r$, define $|phi_alpha^A chevron.r := sum_(s_1, dots.c, s_j) (tilde(A)^([1] s_1) dots.c tilde(A)^([j] s_j))_(1 alpha) |s_1 dots.c s_j chevron.r$. Applying left-canonicity inductively from site $1$ to site $j$ gives
  $ chevron.l phi_alpha^A | phi_beta^A chevron.r = sum_(s_1, dots.c, s_j) ((tilde(A)^([j] s_j))^* dots.c (tilde(A)^([1] s_1))^* tilde(A)^([1] s_1) dots.c tilde(A)^([j] s_j))_(alpha beta) = delta_(alpha beta), $
  and symmetrically ${|phi_alpha^B chevron.r}_(alpha = 1)^r$ is orthonormal. Thus $|psi chevron.r = sum_(alpha = 1)^r lambda_alpha |phi_alpha^A chevron.r times.o |phi_alpha^B chevron.r$ is a Schmidt decomposition with Schmidt rank $r <= D_j <= D$ and strictly positive Schmidt values $lambda_alpha > 0$.

  For (2), the nonzero eigenvalues of $rho_A$ are $p_alpha = lambda_alpha^2$ ($alpha = 1, dots.c, r$). By Klein's inequality $D(rho_A || I_r / r) >= 0$ (#part-ref(<p6-mq-thm-dpi>, [Part VI, Extended Note 9])), $S(rho_A) = -sum_(alpha = 1)^r p_alpha ln p_alpha <= ln r <= ln D$. For a periodic MPS, writing $op("Tr")(A^(s_1) dots.c A^(s_L)) = sum_(alpha, beta = 1)^D (A^(s_1) dots.c A^(s_j))_(alpha beta) (A^(s_(j + 1)) dots.c A^(s_L))_(beta alpha)$ exhibits $|psi chevron.r$ as a sum of $D^2$ product states, so $op("rank")(rho_A) <= D^2$ and $S(rho_A) <= 2 ln D$.
] <p11-fwt-proof-mps-area-law>

#theorem("Exponential decay of correlations from transfer-matrix spectral gap")[
  Let $|psi_L chevron.r$ be a uniform periodic MPS of bond dimension $D >= 1$ with transfer matrix $E = sum_(s = 1)^d A^s times.o overline(A)^s$ whose largest eigenvalue $lambda_1 = 1$ is algebraically simple, with right and left eigenvectors $|R chevron.r$ and $chevron.l L |$ normalized by $chevron.l L | R chevron.r = 1$, and whose remaining eigenvalues satisfy $|lambda_i| <= lambda_2 < 1$. Then for any local observables $O_1, O_2 in M_d(CC)$ placed at sites $1$ and $r + 1$ ($r >= 1$), the connected correlation function in the thermodynamic limit $L -> infinity$ vanishes identically for all $r >= D^2$ if $lambda_2 = 0$ (in particular for $D = 1$), and for $lambda_2 > 0$ obeys
  $ |lim_(L -> infinity) (chevron.l O_1 O_2 chevron.r_L - chevron.l O_1 chevron.r_L chevron.l O_2 chevron.r_L)| <= C_(O_1, O_2) r^(max(D^2 - 2, 0)) lambda_2^(r - 1), $
  so the transfer spectral gap upper-bounds every observable-specific correlation length by $xi_"max" := 1 / ln(1 / lambda_2)$ (with the polynomial factor replaced by $1$ when $E$ is diagonalizable on $ker(chevron.l L |)$).
] <p11-fwt-thm-mps-decay>

#proof[
  Let $P := |R chevron.r chevron.l L|$ be the rank-$1$ spectral projection onto the $lambda_1 = 1$ eigenspace ($P^2 = P$, $E P = P E = P$) and $Q := I - P$ the complementary projection onto the $E$-invariant subspace $"ran"(Q) = ker(chevron.l L |)$ of dimension $D^2 - 1$, on which the restricted operator $T := E|_("ran"(Q))$ has spectral radius $rho(T) <= lambda_2 < 1$. Setting $B_k := E^k Q$ for every integer $k >= 0$ (so $B_0 = Q$ and $B_k = (E Q)^k$ for $k >= 1$), we have $E^k = E^k (P + Q) = P + B_k$ for *all* $k >= 0$.
  Expressing contractions via $E$ and $E_O$ from @p11-fwt-def-mps gives $chevron.l psi_L | psi_L chevron.r = op("Tr")(E^L) = 1 + op("Tr")(B_L) -> 1$ as $L -> infinity$, and similarly
  $ lim_(L -> infinity) chevron.l O_1 chevron.r_L = lim_(L -> infinity) (op("Tr")(E_(O_1) E^(L - 1))) / (op("Tr")(E^L)) = chevron.l L | E_(O_1) | R chevron.r, $
  $ lim_(L -> infinity) chevron.l O_1 O_2 chevron.r_L = lim_(L -> infinity) (op("Tr")(E_(O_1) E^(r - 1) E_(O_2) E^(L - r - 1))) / (op("Tr")(E^L)) = chevron.l L | E_(O_1) E^(r - 1) E_(O_2) | R chevron.r. $
  Substituting $E^(r - 1) = P + B_(r - 1)$ (valid even at $r = 1$, where $B_0 = Q$) cancels the disconnected term $chevron.l L | E_(O_1) | R chevron.r chevron.l L | E_(O_2) | R chevron.r$ identically, leaving
  $ |lim_(L -> infinity) (chevron.l O_1 O_2 chevron.r_L - chevron.l O_1 chevron.r_L chevron.l O_2 chevron.r_L)| = |chevron.l L | E_(O_1) B_(r - 1) E_(O_2) | R chevron.r| <= ||chevron.l L | E_(O_1)||_2 dot.c ||E_(O_2) |R chevron.r||_2 dot.c ||B_(r - 1)||_"op". $
  If $D = 1$, then $"ran"(Q) = {0}$ and $B_(r - 1) = 0$ for all $r >= 1$. For $D >= 2$, if $lambda_2 = 0$ then $T$ is nilpotent on the $(D^2 - 1)$-dimensional space $"ran"(Q)$, so $T^(D^2 - 1) = 0$ and $B_(r - 1) = 0$ for all $r >= D^2$. If $lambda_2 > 0$, decompose $T$ into Jordan blocks $J_m(lambda) = lambda I_m + N_m$ on $"ran"(Q)$ with $m <= D^2 - 1$ and $|lambda| <= lambda_2$; for $k = r - 1 >= 0$, truncating $(lambda I_m + N_m)^k = sum_(j = 0)^(min(k, m - 1)) binom(k, j) lambda^(k - j) N_m^j$ (with $0^0 := 1$) yields $||J_m(lambda)^(r - 1)||_"op" <= C_(m, lambda_2) r^(m - 1) lambda_2^(r - 1)$, giving the stated bound with $m - 1 <= D^2 - 2$.
] <p11-fwt-proof-mps-decay>

Generalizing the 1D chain geometry of MPS to higher-dimensional lattices and hyperbolic graphs captures both gapped $d$-dimensional phases and critical or holographic quantum states.

#definition("PEPS, MERA, and holographic HaPPY tensor network codes")[
  + *(PEPS)* A *Projected Entangled Pair State* on a graph $G = (V, E)$ assigns to each vertex $v in V$ a tensor $A^([v] s_v)$ with one physical index $s_v$ and one bond index of dimension $D$ per incident edge $e in delta v$, contracting pairs of indices across every edge $e in E$.
  + *(MERA)* A *Multiscale Entanglement Renormalization Ansatz* is a layered hyperbolic circuit alternating unitary *disentanglers* $u : (CC^D)^(times.o 2) -> (CC^D)^(times.o 2)$ and isometric *coarse-grainers* $w : CC^D -> (CC^D)^(times.o 2)$ ($w^* w = I_D$). A boundary interval $A$ of length $ell$ has a causal cone narrowing exponentially to depth $O(ln ell)$, naturally producing critical logarithmic scaling $S(rho_A) = O(ln ell)$.
  + *(Perfect tensors and HaPPY codes)* A $2 m$-index tensor $T_(a_1 dots.c a_(2 m))$ with each leg of dimension $D$ and Frobenius norm $||T||_2^2 = D^m$ is a *perfect tensor* if for every bipartition of $[2 m]$ into $S$ and $S^c$ with $|S| <= m$, reshaping $T$ into a map $CC^(D^(|S|)) -> CC^(D^(2 m - |S|))$ yields $D^((m - |S|) / 2)$ times an isometry (so balanced bipartitions $|S| = m$ are unitary). Tiling the hyperbolic disk (for instance, with the ${5, 4}$ pentagon tiling and $6$-leg perfect tensors) so that each tile carries $5$ planar bond legs and $1$ uncontracted *bulk logical leg* defines a *HaPPY holographic tensor network code* $V : cal(H)_"bulk" -> cal(H)_"bdy"$ (Pastawski--Yoshida--Harlow--Preskill 2015).
] <p11-fwt-def-peps-mera-happy>

#proposition("Cut-set entropy bound and discrete Ryu\u{2013}Takayanagi formula")[
  Let $|psi chevron.r$ be any normalized state defined by a tensor network on a graph $G$ with bond dimension $D$ on every edge, and let $A$ be a subset of boundary legs.
  + For every edge cut $gamma$ separating $A$ from its boundary complement $A^c$, the entanglement entropy obeys $S(rho_A) <= |gamma| ln D$; hence $S(rho_A) <= (min_gamma |gamma|) ln D$ (yielding the $d$-dimensional area law $S(rho_A) <= |partial A| ln D$ for PEPS).
  + Suppose a minimal cut $gamma_A$ splits the network (contracted along normalized maximally entangled edge states $D^(-1 / 2) sum_(j = 1)^D |j chevron.r |j chevron.r$, equivalently normalizing raw Kronecker contraction by $D^(-|gamma_A| / 2)$) into two isometric cut-to-boundary maps $V_A : cal(H)_(gamma_A) -> cal(H)_A$ and $V_(A^c) : cal(H)_(gamma_A) -> cal(H)_(A^c)$ (in a HaPPY perfect-tensor code with pure product bulk inputs, this holds when the greedy geodesic algorithm ensures both bulk-to-cut and cut-to-boundary contractions are isometric). Then $|psi chevron.r = D^(-|gamma_A| / 2) (V_A times.o V_(A^c)) sum_(alpha = 1)^(D^(|gamma_A|)) |alpha chevron.r |alpha chevron.r$ has unit norm and $rho_A$ saturates the *discrete Ryu--Takayanagi formula*:
    $ S(rho_A) = |gamma_A| ln D. $
] <p11-fwt-prop-rt-bound>

#proof[
  Cutting the $|gamma|$ edges separating $A$ from $A^c$ decomposes $|psi chevron.r = sum_(alpha = 1)^(D^(|gamma|)) |u_alpha^A chevron.r times.o |v_alpha^(A^c) chevron.r$, where $alpha$ labels basis states on the cut space $cal(H)_gamma tilde.equiv (CC^D)^(times.o |gamma|)$. Thus $op("rank")(rho_A) <= D^(|gamma|)$, and Klein's inequality gives $S(rho_A) <= ln(D^(|gamma|)) = |gamma| ln D$. Under the hypothesis of (2), $V_A^* V_A = I_(gamma_A)$ and $V_(A^c)^* V_(A^c) = I_(gamma_A)$ imply $||psi||_2^2 = D^(-|gamma_A|) sum_alpha 1 = 1$ and $rho_A = op("Tr")_(A^c)(|psi chevron.r chevron.l psi|) = D^(-|gamma_A|) V_A V_A^*$. Since $V_A V_A^*$ is an orthogonal projection of rank $D^(|gamma_A|)$, all $D^(|gamma_A|)$ nonzero eigenvalues of $rho_A$ equal $D^(-|gamma_A|)$, yielding $S(rho_A) = |gamma_A| ln D$.
] <p11-fwt-proof-rt-bound>

== Stabilizer Quantum Error Correction and Entanglement Wedge Reconstruction <p11-fwt-sec-qec>

In quantum mechanics, the no-cloning theorem forbids protecting quantum information by classical repetition. Quantum error correction (QEC) instead embeds logical qubits into an entangled code subspace $cal(C) subset.eq cal(H)$ so that, after a suitable unitary recombination of the Kraus error operators, the nonzero rotated errors map $cal(C)$ isometrically into mutually orthogonal syndrome subspaces without revealing the encoded state.

#definition("Pauli group, stabilizer subgroup, and [[n, k, d]] codes")[
  Let $I, X = mat(0, 1; 1, 0), Y = mat(0, -i; i, 0), Z = mat(1, 0; 0, -1)$ be the single-qubit Pauli matrices. The *$n$-qubit Pauli group* is
  $ cal(P)_n := {i^m P_1 times.o dots.c times.o P_n : m in {0, 1, 2, 3}, thin P_j in {I, X, Y, Z}}, $
  whose elements pairwise either commute or anticommute; the *weight* $"wt"(E)$ of $E in cal(P)_n$ is the number of non-identity tensor factors. A *stabilizer subgroup* is an abelian subgroup $cal(S) subset.eq cal(P)_n$ with $-I in.not cal(S)$. Its elements are Hermitian involutions ($g^2 = I$), so $cal(S) tilde.equiv (ZZ slash 2 ZZ)^(n - k)$ is generated by $n - k$ independent commuting generators $g_1, dots.c, g_(n - k)$. The *code subspace* is
  $ cal(C) := {|psi chevron.r in (CC^2)^(times.o n) : g |psi chevron.r = |psi chevron.r "for all" g in cal(S)}, quad P_cal(C) = 1 / (|cal(S)|) sum_(g in cal(S)) g = product_(j = 1)^(n - k) (I + g_j) / 2, $
  of dimension $op("Tr")(P_cal(C)) = 2^n / 2^(n - k) = 2^k$ ($k$ logical qubits). Letting $N(cal(S)) := {E in cal(P)_n : E g = g E "for all" g in cal(S)}$ be the centralizer of $cal(S)$ in $cal(P)_n$, the *code distance* is $d := min{"wt"(E) : E in N(cal(S)) without chevron.l i I, cal(S) chevron.r}$ (for $k > 0$), defining an *$[[n, k, d]]$ stabilizer code*.
] <p11-fwt-def-stabilizer>

The exact criterion governing when an arbitrary quantum channel (#part-ref(<p6-mq-thm-choi-kraus>, [Part VI, Extended Note 9])) can be inverted on a code subspace is the Knill--Laflamme theorem.

#theorem("Knill\u{2013}Laflamme necessary and sufficient QEC conditions")[
  Let $cal(C) subset.eq cal(H)$ be a nonzero code subspace of a finite-dimensional Hilbert space $cal(H)$ with orthogonal projection $P$, and let $cal(E)(rho) = sum_(a = 1)^m E_a rho E_a^*$ be a CPTP noise channel. There exists a CPTP recovery channel $cal(R)$ such that $(cal(R) compose cal(E))(rho) = rho$ for every density operator $rho$ supported on $cal(C)$ ($P rho P = rho$) if and only if there exists a Hermitian matrix $C = (C_(a b))_(a, b = 1)^m$ such that
  $ P E_a^* E_b P = C_(a b) P quad "for all" a, b in {1, dots.c, m}. $
] <p11-fwt-thm-knill-laflamme>

#proof[
  *($=>$ Necessity).* Because $cal(H)$ is finite-dimensional, the Choi--Kraus theorem (#part-ref(<p6-mq-thm-choi-kraus>, [Part VI, Extended Note 9])) represents $cal(R)$ with finitely many Kraus operators $cal(R)(sigma) = sum_(r = 1)^s R_r sigma R_r^*$ satisfying $sum_r R_r^* R_r = I$. For any unit vector $|psi chevron.r in cal(C)$, substituting $rho = |psi chevron.r chevron.l psi|$ gives
  $ sum_(r, a) (R_r E_a |psi chevron.r) (R_r E_a |psi chevron.r)^* = |psi chevron.r chevron.l psi|. $
  Since each summand is positive semidefinite and the right-hand side has rank $1$, every vector $R_r E_a |psi chevron.r$ must be proportional to $|psi chevron.r|$: $R_r E_a |psi chevron.r = alpha_(r a)(psi) |psi chevron.r$, and by homogeneity this extends to every nonzero vector in $cal(C)$. If $dim cal(C) = 1$, this directly yields $R_r E_a P = alpha_(r a) P$; if $dim cal(C) >= 2$, then for any linearly independent $|u chevron.r, |v chevron.r in cal(C)$, linearity gives $alpha_(r a)(u + v)(|u chevron.r + |v chevron.r) = alpha_(r a)(u) |u chevron.r + alpha_(r a)(v) |v chevron.r$, forcing $alpha_(r a)(u) = alpha_(r a)(v) =: alpha_(r a)$ independent of $|psi chevron.r$. Thus $R_r E_a P = alpha_(r a) P$ for all $r, a$. Using $sum_r R_r^* R_r = I$,
  $ P E_a^* E_b P = P E_a^* (sum_(r = 1)^s R_r^* R_r) E_b P = sum_(r = 1)^s (R_r E_a P)^* (R_r E_b P) = (sum_(r = 1)^s overline(alpha)_(r a) alpha_(r b)) P =: C_(a b) P, $
  with $C$ manifestly Hermitian (and positive semidefinite).

  *($<=$ Sufficiency).* Assume $P E_a^* E_b P = C_(a b) P$. For any $v in CC^m$ and unit vector $|psi chevron.r in cal(C)$, $v^* C v = ||(sum_a v_a E_a) |psi chevron.r||_2^2 >= 0$, so $C$ is positive semidefinite. Choose a unitary $U in U(m)$ diagonalizing $C$: $U^* C U = "diag"(d_1, dots.c, d_m)$ with $d_k >= 0$. Define rotated Kraus operators $F_k := sum_(a = 1)^m U_(a k) E_a$, which implement the exact same channel $cal(E)(rho) = sum_k F_k rho F_k^*$ and satisfy
  $ P F_j^* F_k P = sum_(a, b) overline(U)_(a j) U_(b k) P E_a^* E_b P = (U^* C U)_(j k) P = d_k delta_(j k) P. $
  Whenever $d_k = 0$, $(F_k P)^* (F_k P) = 0$ forces $F_k P = 0$. For each index $k$ with $d_k > 0$, define $U_k := d_k^(-1 / 2) F_k P$ and $P_k := U_k U_k^* = d_k^(-1) F_k P F_k^*$. Then $U_j^* U_k = (d_j d_k)^(-1 / 2) P F_j^* F_k P = delta_(j k) P$, whence $P_j P_k = U_j (U_j^* U_k) U_k^* = delta_(j k) P_k$: the operators ${P_k}_(d_k > 0)$ are pairwise orthogonal orthogonal projections onto mutually orthogonal syndrome subspaces. Set $Q := I - sum_(d_k > 0) P_k$ (also an orthogonal projection) and define recovery Kraus operators $R_k := U_k^* = d_k^(-1 / 2) P F_k^*$ for $d_k > 0$, together with $R_0 := Q$.

  Completeness holds by construction: $R_0^* R_0 + sum_(d_k > 0) R_k^* R_k = Q + sum_(d_k > 0) P_k = I$, so $cal(R)(sigma) := R_0 sigma R_0^* + sum_(d_k > 0) R_k sigma R_k^*$ is CPTP. Moreover, for $d_j > 0$ and any $k$, $R_j F_k P = d_j^(-1 / 2) P F_j^* F_k P = sqrt(d_j) delta_(j k) P$; for $R_0 = Q$, if $d_k = 0$ then $F_k P = 0$ immediately gives $Q F_k P = 0$, while if $d_k > 0$ then $Q F_k P = Q (sqrt(d_k) P_k U_k) = 0$ since $Q P_k = 0$. Because $cal(E)$ is trace-preserving, $P = P (sum_k F_k^* F_k) P = (sum_(d_k > 0) d_k) P$, forcing $sum_(d_k > 0) d_k = 1$. Therefore, for every $rho = P rho P$,
  $ (cal(R) compose cal(E))(rho) = sum_(d_j > 0, k) (R_j F_k P) rho (R_j F_k P)^* + sum_k (Q F_k P) rho (Q F_k P)^* = (sum_(d_j > 0) d_j) P rho P = rho. $
] <p11-fwt-proof-knill-laflamme>

For a stabilizer code (@p11-fwt-def-stabilizer) and Pauli errors ${E_a} subset.eq cal(P)_n$, the product $E := E_a^* E_b$ satisfies $P_cal(C) E P_cal(C) = c P_cal(C)$ whenever either $E in chevron.l i I, cal(S) chevron.r$ (acting as a scalar on $cal(C)$) or $E$ anticommutes with some $g in cal(S)$ (since then $P_cal(C) E P_cal(C) = P_cal(C) g E P_cal(C) = -P_cal(C) E g P_cal(C) = 0$). By @p11-fwt-thm-knill-laflamme, an $[[n, k, d]]$ stabilizer code therefore corrects every set of Pauli errors of weight $< d / 2$ (and every erasure of $< d$ known qubits).

#proposition("Kitaev's toric code [[2 L^2, 2, L]] and Z_2 homology")[
  For $L >= 2$, place one physical qubit on each edge of an $L times L$ square cell decomposition of the $2$-torus $TT^2 = RR^2 slash (L ZZ)^2$ with vertex set $V = (ZZ slash L ZZ)^2$ ($|V| = L^2$ vertices, $|E| = 2 L^2$ edges---retaining distinct parallel edges when $L = 2$---and $|F| = L^2$ plaquettes). Define the star and plaquette operators
  $ A_v := product_(e in delta v) X_e quad (v in V), quad B_p := product_(e in partial p) Z_e quad (p in F). $
  Then $cal(S) := chevron.l A_v, B_p : v in V, thin p in F chevron.r$ defines a topological stabilizer code with parameters $[[2 L^2, 2, L]]$, whose logical $Z$-operators and logical $X$-operators are canonically indexed by the $ZZ slash 2 ZZ$ homology and cohomology groups $H_1(TT^2; ZZ slash 2 ZZ) tilde.equiv (ZZ slash 2 ZZ)^2$ and $H^1(TT^2; ZZ slash 2 ZZ) tilde.equiv (ZZ slash 2 ZZ)^2$ (#part-ref(<co4-u2-sec-computations>, [Part V Core Chapter 4])).
] <p11-fwt-prop-toric-code>

#proof[
  All $A_v$ pairwise commute, all $B_p$ pairwise commute, and any vertex star $delta v$ shares $0$ or $2$ edges with any plaquette boundary $partial p$, so $A_v B_p = (-1)^(|delta v inter partial p|) B_p A_v = B_p A_v$. The vector $|Omega chevron.r := (product_(v in V) (I + A_v)) |0 chevron.r^(times.o 2 L^2)$ is nonzero: expanding the product yields a sum of computational-basis states with nonnegative integer coefficients (terms repeat because $product_v A_v = I$, giving the identity term $|0 chevron.r^(times.o 2 L^2)$ positive coefficient $2$), and $A_v |Omega chevron.r = B_p |Omega chevron.r = |Omega chevron.r$ for all $v, p$, proving $-I in.not cal(S)$.

  Because each edge meets two vertices and two plaquettes, $product_(v in V) A_v = I$ and $product_(p in F) B_p = I$. Conversely, if $product_(v in S) A_v = I$ for $S subset.eq V$, every edge has an even number of endpoints in $S$, so connectedness of the torus lattice forces $S = emptyset$ or $S = V$; identically $product_(p in T) B_p = I$ forces $T = emptyset$ or $T = F$, and no nontrivial $X$-product equals a $Z$-product. Thus $cal(S)$ has $(L^2 - 1) + (L^2 - 1) = 2 L^2 - 2$ independent generators, giving $n = 2 L^2$ and $k = 2 L^2 - (2 L^2 - 2) = 2$.

  Up to a phase $i^m$, every Pauli operator $E in cal(P)_(2 L^2)$ writes uniquely as $E = X(x) Z(z)$ for indicator chains $x, z in (ZZ slash 2 ZZ)^E$ (with $Y$ on edge $e$ corresponding to $x_e = z_e = 1$), of weight $"wt"(E) = |"supp"(x) union "supp"(z)| >= max(|"supp"(x)|, |"supp"(z)|)$. Commutation of $E$ with every $A_v$ depends only on $Z(z)$ and holds iff $partial z = 0$ ($z in Z_1(TT^2; ZZ slash 2 ZZ)$ is a primal $1$-cycle); commutation with every $B_p$ depends only on $X(x)$ and holds iff $x$ is a dual $1$-cycle (primal $1$-cocycle $delta x = 0$, $x in Z^1(TT^2; ZZ slash 2 ZZ)$). Moreover, $E in chevron.l i I, cal(S) chevron.r$ iff $z in B_1$ (a sum of plaquette boundaries) and $x in B^1$ (a sum of vertex stars). Thus $E in N(cal(S)) without chevron.l i I, cal(S) chevron.r$ iff at least one of $[z] in H_1(TT^2; ZZ slash 2 ZZ) tilde.equiv (ZZ slash 2 ZZ)^2$ or $[x] in H^1(TT^2; ZZ slash 2 ZZ) tilde.equiv (ZZ slash 2 ZZ)^2$ is nonzero. Any homologically nontrivial $ZZ slash 2 ZZ$ cycle on the primal or dual $L times L$ torus lattice contains a non-contractible winding cycle of at least $L$ edges, giving $"wt"(E) = |"supp"(x) union "supp"(z)| >= L$, while straight meridian/longitude $Z$- or $X$-loops achieve weight $L$; hence $d = L$.
] <p11-fwt-proof-toric-code>

Introducing rough and smooth boundaries on a planar patch of the same square lattice yields the *surface code* (encoding $k = 1$ logical qubit with strictly local planar checks of weight at most $4$---$4$-body in the bulk and $3$-body along the boundaries), the leading architecture for fault-tolerant quantum computing.

Finally, generalizing QEC from a code subspace $cal(C)$ to a *von Neumann subalgebra* $cal(M) subset.eq cal(B)(cal(H)_"code")$ connects quantum error correction directly to AdS/CFT holography and Part VI's Tomita--Takesaki modular theory (#part-ref(<p6-note-modular-qinfo>, [Part VI, Extended Note 9])).

#theorem("Operator-algebra QEC and algebraic entanglement wedge reconstruction")[
  Let $V : cal(H)_"code" -> cal(H)_A times.o cal(H)_(A^c)$ be an isometric encoding into a finite-dimensional bipartite Hilbert space, let $cal(M) subset.eq cal(B)(cal(H)_"code")$ be a von Neumann subalgebra with Wedderburn decomposition $cal(H)_"code" = plus.o.big_alpha (cal(H)_(a_alpha) times.o cal(H)_(macron(a)_alpha))$ and $cal(M) = plus.o.big_alpha (cal(B)(cal(H)_(a_alpha)) times.o I_(macron(a)_alpha))$, and for any code state $rho$ write $rho_A := op("Tr")_(A^c)(V rho V^*)$ and $rho_(A^c) := op("Tr")_A(V rho V^*)$. The following are equivalent:
  + *(Complementary entanglement wedge reconstruction)* Every $a in cal(M)$ has a representation $O_A in cal(B)(cal(H)_A)$ with $(O_A times.o I_(A^c)) V = V a$ and $(O_A^* times.o I_(A^c)) V = V a^*$; symmetrically every $a' in cal(M)'$ has $O_(A^c) in cal(B)(cal(H)_(A^c))$ with $(I_A times.o O_(A^c)) V = V a'$ and $(I_A times.o O_(A^c)^*) V = V (a')^*$.
  + *(JLMS relative entropy equality)* For all code states $rho, sigma$, $D(rho_A || sigma_A) = D(rho|_cal(M) || sigma|_cal(M))$ and $D(rho_(A^c) || sigma_(A^c)) = D(rho|_(cal(M)') || sigma|_(cal(M)'))$.
  + *(Algebraic Ryu--Takayanagi formula)* There exists a positive central *area operator* $cal(L)_A = plus.o.big_alpha s_alpha I_(a_alpha) times.o I_(macron(a)_alpha) in cal(M) inter cal(M)'$ such that for every code state $rho$,
    $ S(rho_A) = op("Tr")(rho cal(L)_A) + S(rho|_cal(M)), quad S(rho_(A^c)) = op("Tr")(rho cal(L)_A) + S(rho|_(cal(M)')). $
  Moreover, whenever (1)--(3) hold, for every full-rank code state $sigma$ the boundary modular flow $sigma_t^(sigma_A)(O_A) := sigma_A^(i t) O_A sigma_A^(-i t)$ on $"supp"(sigma_A) = P_A := "supp"(op("Tr")_(A^c)(V V^*))$ (#part-ref(<p6-mq-thm-tomita-takesaki>, [Part VI, Extended Note 9])) intertwines the bulk modular flow on $cal(M)$: for every $a in cal(M)$, the unique representative $O_A$ supported on $P_A$ satisfies $(sigma_t^(sigma_A)(O_A) times.o I_(A^c)) V = V sigma_t^(sigma|_cal(M))(a)$ for all $t in RR$ (and symmetrically on $"supp"(sigma_(A^c))$ and $cal(M)'$).
] <p11-fwt-thm-ewr>

#proof-sketch[
  We prove (1) $=>$ (3), (1) $=>$ (2), and the modular-intertwining consequence directly, outline (2) $=>$ (1) via Petz recovery, and cite Harlow (2017), Dong--Harlow--Wall (2016), and Kang--Kolchmeyer (2019) for (3) $=>$ (1) and continuum generalizations.

  Assume (1), and compress any representatives $O_A$ of $a in cal(M)$ to $P_A := "supp"(op("Tr")_(A^c)(V V^*))$ via $O_A |-> P_A O_A P_A$: on $P_A cal(H)_A$, the compressed representative of each $a in cal(M)$ is unique and defines a unital $*$-representation of $cal(M)$ (and symmetrically on $P_(A^c) cal(H)_(A^c)$ for $cal(M)'$). Applying finite-dimensional $*$-representation theory on these support subspaces yields unitaries $U_A$ on $cal(H)_A$ and $U_(A^c)$ on $cal(H)_(A^c)$ such that $(U_A times.o U_(A^c)) V$ maps each sector basis vector $|i, j; alpha chevron.r in cal(H)_(a_alpha) times.o cal(H)_(macron(a)_alpha)$ to $|i chevron.r_(A_alpha^1) times.o |j chevron.r_(A^c_alpha^1) times.o |chi_alpha chevron.r_(A_alpha^2 A^c_alpha^2)$, where the entangled resource state $|chi_alpha chevron.r$ depends *only* on the sector $alpha$. Tracing out $A^c$ gives
  $ rho_A = U_A^* (plus.o.big_alpha p_alpha thin rho_(a_alpha) times.o chi_(A_alpha^2)) U_A, quad chi_(A_alpha^2) := op("Tr")_(A^c_alpha^2)(|chi_alpha chevron.r chevron.l chi_alpha|), $
  where $p_alpha$ are the sector weights and $rho|_cal(M) = plus.o.big_alpha p_alpha rho_(a_alpha)$. Computing von Neumann entropy directly yields $S(rho_A) = sum_alpha p_alpha S(chi_(A_alpha^2)) + (-sum_alpha p_alpha ln p_alpha + sum_alpha p_alpha S(rho_(a_alpha))) = op("Tr")(rho cal(L)_A) + S(rho|_cal(M))$ with $s_alpha := S(chi_(A_alpha^2))$, proving (3). Similarly, Umegaki relative entropy cancels the state-independent factors $D(chi_(A_alpha^2) || chi_(A_alpha^2)) = 0$, giving $D(rho_A || sigma_A) = D(rho|_cal(M) || sigma|_cal(M))$ and proving (2). For any full-rank code state $sigma$, $"supp"(sigma_A) = P_A$, and conjugating the canonical representative $O_A = U_A^* (plus.o.big_alpha a_alpha times.o P_(chi_(A_alpha^2))) U_A$ by $sigma_A^(i t)$ cancels $p_alpha^(i t)$ and $chi_(A_alpha^2)^(i t)$, yielding modular intertwining on $"supp"(sigma_A)$ (note that modular covariance alone does not imply (1), as seen by taking $cal(H)_A = CC$, $V = "id"$ into $CC times.o cal(H)_"code"$, and $cal(M) = cal(B)(cal(H)_"code")$ with $dim cal(H)_"code" >= 2$).

  For (2) $=>$ (1), let $T_cal(M)$ be the trace-preserving conditional expectation projecting code states onto their $cal(M)$-restrictions ($T_cal(M)(rho) = plus.o.big_alpha p_alpha rho_(a_alpha) times.o I_(macron(a)_alpha) / dim cal(H)_(macron(a)_alpha)$). Under JLMS (2), if $T_cal(M)(rho) = T_cal(M)(sigma)$, then $D(rho_A || sigma_A) = D(rho|_cal(M) || sigma|_cal(M)) = 0$, so Klein's inequality (#part-ref(<p6-mq-thm-dpi>, [Part VI, Extended Note 9])) forces $rho_A = sigma_A$. Hence the boundary channel $cal(N)_A(rho) := op("Tr")_(A^c)(V rho V^*)$ factors as $cal(N)_A = tilde(cal(N))_A compose T_cal(M)$ for a CPTP map $tilde(cal(N))_A$ on $cal(M)$-states obeying exact data-processing equality $D(tilde(cal(N))_A(tau_1) || tilde(cal(N))_A(tau_2)) = D(tau_1 || tau_2)$. Fixing a full-rank state $tau = T_cal(M)(sigma)$, Petz's recovery theorem (1988) shows that $cal(R)_(tau, tilde(cal(N))_A)(Y) := tau^(1 / 2) tilde(cal(N))_A^*(tilde(cal(N))_A(tau)^(-1 / 2) Y tilde(cal(N))_A(tau)^(-1 / 2)) tau^(1 / 2)$ (extended to a CPTP map) inverts $tilde(cal(N))_A$ on all $cal(M)$-states. Its unital completely positive adjoint $cal(R)^*$ therefore satisfies $cal(N)_A^*(cal(R)^*(a)) = a$ for all $a in cal(M)$. Setting $O_A := cal(R)^*(a)$ and applying the Kadison--Schwarz inequality to both UCP maps $cal(N)_A^*$ and $cal(R)^*$ squeezes $a^* a = cal(N)_A^*(O_A)^* cal(N)_A^*(O_A) <= cal(N)_A^*(O_A^* O_A) <= cal(N)_A^*(cal(R)^*(a^* a)) = a^* a$, forcing $((O_A times.o I_(A^c)) V - V a)^* ((O_A times.o I_(A^c)) V - V a) = 0$ and hence $(O_A times.o I_(A^c)) V = V a$ (and identically for $a^*$, and symmetrically on $A^c$ and $cal(M)'$). In continuum Type $"III"_1$ algebraic QFT, for a unital von Neumann subalgebra inclusion $cal(N) subset.eq cal(M)_A$ with a faithful normal state $omega$, Takesaki's conditional-expectation theorem equates invariance of $cal(N)$ under the boundary Tomita--Takesaki modular automorphism group $sigma_t^omega$ (#part-ref(<p6-mq-thm-tomita-takesaki>, [Part VI, Extended Note 9])) with the existence of an $omega$-preserving normal conditional expectation $E : cal(M)_A -> cal(N)$, in which case Araki relative entropy equality holds for all normal states $phi = phi|_cal(N) compose E$ recovered by $E$.
] <p11-fwt-sketch-ewr>

#key-idea[
  *Unifying synthesis.* Replace the deterministic perfect tensors of a HaPPY network (@p11-fwt-def-peps-mera-happy) with independent *Haar-random* vertex tensors of large bond dimension $D$, producing an unnormalized boundary state $|Psi chevron.r$ with unnormalized reduced operator $sigma_A := op("Tr")_(A^c)(|Psi chevron.r chevron.l Psi|)$. Applying the $k = 2$ Weingarten formula (@p11-fwt-prop-wg-k1-k2) at every vertex maps $EE[op("Tr")(sigma_A^2)]$ and $EE[||Psi||_2^4]$ *separately* to partition functions of a classical ferromagnetic Ising model on the bulk graph with opposite boundary pinning on $A$ vs. $A^c$ (rather than directly computing the exact normalized purity $EE[op("Tr")(sigma_A^2) / ||Psi||_2^4]$ at finite $D$). On suitable graphs, large-$D$ concentration transfers the minimal-domain-wall asymptotics to the normalized purity. This yields the leading R#("\u{00E9}")nyi-$2$ entropy $S_2(rho_A) = |gamma_A| ln D + o(ln D)$, where $gamma_A$ is the minimal wall. Combining this with $S_2(rho_A) <= S(rho_A) <= |gamma_A| ln D$ (@p11-fwt-prop-rt-bound) gives the leading Ryu--Takayanagi entropy law.

  Recovery is a separate step. In the encoded model of Hayden--Nezami--Qi--Thomas--Walter--Yang (2016, Sec. 4.2 and Appendix B), an erasure-correction condition tests whether the wedge subsystem's logical reference decouples from the erased boundary complement together with the other logical references. Approximate wedge reconstruction needs quantitative control of that decoupling, or another bound on the channel recovery error; the leading entropy law alone gives neither.
] <p11-fwt-key-unification>

#reference-note[
  Free probability, non-crossing partitions, $R$-/$S$-transforms, and asymptotic freeness follow Nica--Speicher, *Lectures on the Combinatorics of Free Probability* (Cambridge, 2006) and Mingo--Speicher, *Free Probability and Random Matrices* (Springer, 2017); Schur--Weyl duality and Weingarten calculus follow Collins (2003), Collins--#("\u{015A}")niady (2006), and Mele, "Introduction to Haar Measure Tools in Quantum Information" (*Quantum* 8, 2024); tensor networks follow P#("\u{00E9}")rez-Garc#("\u{00ED}")a--Verstraete--Wolf--Cirac (2007), Vidal (2007), and Cirac--P#("\u{00E9}")rez-Garc#("\u{00ED}")a--Schuch--Verstraete (*Rev. Mod. Phys.* 93, 2021); stabilizer QEC, toric codes, and holographic entanglement wedge reconstruction follow Gottesman (1997), Kitaev (2003), Pastawski--Yoshida--Harlow--Preskill (2015), and Harlow (*Commun. Math. Phys.* 354, 2017).
] <p11-fwt-ref-sources>

== Exercises <p11-fwt-sec-exercises>

#exercise("Free Poisson (Marchenko\u{2013}Pastur) law from the R-transform")[
  Let $a$ be a self-adjoint element in a $*$-probability space whose free cumulants are all equal to $lambda > 0$: $kappa_n(a) = lambda$ for every $n >= 1$ (the free analogue of a Poisson variable of rate $lambda$). Verify $R_a(w) = lambda / (1 - w)$, use @p11-fwt-thm-cumulants-rs to derive the quadratic equation $z G_a(z)^2 - (z + 1 - lambda) G_a(z) + 1 = 0$, and apply Stieltjes inversion to recover the free Poisson law with density $sqrt((x_+ - x)(x - x_-)) / (2 pi x)$ on $[x_-, x_+] := [(1 - sqrt(lambda))^2, (1 + sqrt(lambda))^2]$ plus an atom $(1 - lambda)_+ delta_0$ (so the total support includes ${0}$ when $lambda < 1$). Check that relative to #part-ref(<p11-hdp-rem-mp>, [Part XI, Extended Note 4]), this free Poisson law is $lambda$ times the sample-covariance Marchenko--Pastur law of aspect ratio $gamma = 1 / lambda$.
] <p11-fwt-exer-free-poisson>

#exercise("Haar trace moments and the k = 3 Weingarten function")[
  + Use @p11-fwt-prop-wg-k1-k2 to show that for every $N >= 2$, $EE_(U ~ "Haar"(U(N)))[|op("Tr")(U)|^4] = 2$, matching the fourth moment $EE[|Z|^4] = 2!$ of a standard complex Gaussian $Z ~ cal(C N)(0, 1)$.
  + For $k = 3$ and $N >= 3$, exploit the conjugacy-class algebra of $S_3$ (class sums $K_1 = e$, $K_2$ of $2$-cycles, $K_3$ of $3$-cycles) to invert the Gram matrix $G = N^3 K_1 + N^2 K_2 + N K_3$ explicitly, obtaining
    $ "Wg"(N, e) = (N^2 - 2) / (N (N^2 - 1)(N^2 - 4)), quad "Wg"(N, (1 thin 2)) = -1 / ((N^2 - 1)(N^2 - 4)), quad "Wg"(N, (1 thin 2 thin 3)) = 2 / (N (N^2 - 1)(N^2 - 4)), $
    and verify agreement with the leading asymptotic formula in #part-ref(<p11-fwt-rem-wg-asymp>, [the remark on large-$N$ Weingarten asymptotics]).
] <p11-fwt-exer-wg-k3>

#exercise("AKLT spin-1 chain as a D = 2 MPS and exact correlation length")[
  Consider the uniform spin-$1$ ($d = 3$) AKLT Matrix Product State of bond dimension $D = 2$ defined by
  $ A^+ = sqrt(2 / 3) mat(0, 1; 0, 0), quad A^0 = -sqrt(1 / 3) mat(1, 0; 0, -1), quad A^- = -sqrt(2 / 3) mat(0, 0; 1, 0). $
  Verify that ${A^+, A^0, A^-}$ is simultaneously left- and right-canonical (@p11-fwt-def-mps), compute the action of the transfer operator $cal(E)(X) = sum_s A^s X (A^s)^*$ on the Pauli basis ${I, X, Y, Z}$ to find all four eigenvalues ${1, -1 / 3, -1 / 3, -1 / 3}$, note that @p11-fwt-thm-mps-decay upper-bounds the correlation length by $xi_"max" = 1 / ln 3$, and verify directly for the spin-$1$ observable $S^z = "diag"(1, 0, -1)$ that $lim_(L -> infinity) chevron.l S_1^z S_(r + 1)^z chevron.r_L = (4 / 3) (-1 / 3)^r$ for all $r >= 1$, saturating $xi = 1 / ln 3$.
] <p11-fwt-exer-aklt>

#exercise("The [[5, 1, 3]] stabilizer code as a 6-leg perfect tensor")[
  Consider the $5$-qubit stabilizer subgroup $cal(S)$ generated by the four cyclic shifts $g_1 = X Z Z X I$, $g_2 = I X Z Z X$, $g_3 = X I X Z Z$, $g_4 = Z X I X Z$, with logical operators $macron(X) = X^(times.o 5)$ and $macron(Z) = Z^(times.o 5)$.
  + Verify that $g_1, dots.c, g_4$ pairwise commute and are independent, and show that the $15$ single-qubit Pauli errors $X_j, Y_j, Z_j$ ($1 <= j <= 5$) produce all $15$ distinct nonzero syndromes in $(ZZ slash 2 ZZ)^4$. Deduce that $d >= 3$ (so @p11-fwt-thm-knill-laflamme guarantees correction of any single-qubit error), and exhibit the weight-$3$ logical Pauli $g_1 macron(X) = -I Y Y I X in N(cal(S)) without chevron.l i I, cal(S) chevron.r$ to establish $d = 3$ (a $[[5, 1, 3]]$ code).
  + Form the normalized $6$-qubit Choi encoding state $|Psi chevron.r := 2^(-1 / 2) (|0_L chevron.r |0 chevron.r + |1_L chevron.r |1 chevron.r)$ stabilized by $g_1 times.o I, dots.c, g_4 times.o I$, $macron(X) times.o X$, and $macron(Z) times.o Z$. Show that every non-identity element of this $6$-qubit stabilizer group has weight at least $4$, deduce that every $3$-qubit reduced density matrix of $|Psi chevron.r$ equals $I_8 / 8$, and conclude that $T := sqrt(8) Psi$ (with $||T||_2^2 = 2^3$) defines a $6$-leg perfect tensor (@p11-fwt-def-peps-mera-happy) building block for the pentagon HaPPY code.
] <p11-fwt-exer-five-qubit>

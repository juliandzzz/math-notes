#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note

= Rigorous Quantum Mechanics, Schrodinger Operators, and Scattering Theory <p6-note-qm-scattering>

The note on general spectral theory (#part-ref(<co4-xc-sec-unbounded>, [Part VI, Extended Note on unbounded operators])) introduced symmetric and self-adjoint operators, deficiency indices, and Stone's theorem (#part-ref(<co4-xc-thm-stone>, [Stone's theorem])), while the note on operator algebras (#part-ref(<co4-xg-sec-fock>, [Part VI, Extended Note on Fock spaces])) built bosonic Fock space. Turning the formal manipulations of quantum mechanics into a rigorous analytic theory requires four pillars: constructing self-adjoint Hamiltonians on concrete domains and computing their spectra; classifying representations of the canonical commutation relations; realizing imaginary-time dynamics via path integrals while explaining why real-time Feynman measures fail to exist; and comparing interacting dynamics with free motion through scattering theory and resolvent resonances. Throughout this note, Hilbert-space inner products $chevron.l u, v chevron.r$ are conjugate-linear in the first slot and linear in the second.

== Self-Adjoint Extensions and Schr#("\u{00F6}")dinger Operators <p6-qms-sec-self-adjoint>

By Stone's theorem, a quantum Hamiltonian $H$ generates a unique unitary evolution $t |-> e^(-i t H)$ if and only if $H$ is self-adjoint (not merely symmetric). For differential operators, symmetry holds on smooth compactly supported functions by integration by parts, whereas self-adjointness encodes the exact boundary conditions or singular behavior at the origin and infinity.

#theorem("von Neumann\u{2019}s theorem on deficiency indices and self-adjoint extensions")[
  Let $T : D(T) -> cal(H)$ be a closed, densely defined symmetric operator on a complex Hilbert space $cal(H)$, and define its *deficiency subspaces* $cal(K)_+ := ker(T^* - i)$ and $cal(K)_- := ker(T^* + i)$, with *deficiency indices* $n_plus.minus(T) := dim cal(K)_plus.minus$. Then:
  + *(First von Neumann formula)* $D(T^*)$ decomposes as the direct sum
    $ D(T^*) = D(T) plus.o cal(K)_+ plus.o cal(K)_-, $
    which is orthogonal with respect to the graph inner product $chevron.l u, v chevron.r_T := chevron.l u, v chevron.r + chevron.l T^* u, T^* v chevron.r$.
  + *(Second von Neumann formula)* The closed symmetric extensions $S$ of $T$ are in bijection with isometries $U : D(U) -> cal(K)_-$ defined on closed subspaces $D(U) subset.eq cal(K)_+$, via
    $ D(S_U) = { u + w_+ + U w_+ : u in D(T), w_+ in D(U) }, quad S_U(u + w_+ + U w_+) = T u + i w_+ - i U w_+. $
    Moreover, $S_U$ is self-adjoint if and only if $U : cal(K)_+ -> cal(K)_-$ is unitary. In particular, $T$ admits a self-adjoint extension if and only if $n_+(T) = n_-(T)$, and $T$ is self-adjoint if and only if $n_+(T) = n_-(T) = 0$.
] <p6-qms-thm-von-neumann>

#proof[
  *(1).* For every $u in D(T)$, symmetry of $T$ gives $chevron.l T u, i u chevron.r + chevron.l i u, T u chevron.r = i chevron.l T u, u chevron.r - i chevron.l u, T u chevron.r = 0$, hence $||(T + i) u||^2 = ||T u||^2 + ||u||^2 >= ||u||^2$. Since $T$ is closed, $op("Ran")(T + i)$ is closed in $cal(H)$. A vector $y in cal(H)$ satisfies $chevron.l (T + i) u, y chevron.r = 0$ for all $u in D(T)$ iff $chevron.l T u, y chevron.r = chevron.l u, i y chevron.r$ for all $u in D(T)$, i.e., $y in D(T^*)$ and $T^* y = i y$. Thus $op("Ran")(T + i)^perp = cal(K)_+$, and $cal(H) = op("Ran")(T + i) plus.o cal(K)_+$.

  Now let $w in D(T^*)$. Decompose $(T^* + i) w = (T + i) u + z$ with $u in D(T)$ and $z in cal(K)_+$. Setting $w_+ := (2 i)^(-1) z in cal(K)_+$, we have $(T^* + i) w_+ = 2 i w_+ = z$, so $(T^* + i)(w - u - w_+) = 0$. Hence $w_- := w - u - w_+ in cal(K)_-$ and $w = u + w_+ + w_-$. To check graph orthogonality, let $u in D(T)$, $w_+ in cal(K)_+$, and $w_- in cal(K)_-$: then
  $
    chevron.l u, w_plus.minus chevron.r_T &= chevron.l u, w_plus.minus chevron.r + chevron.l T u, plus.minus i w_plus.minus chevron.r = chevron.l u, w_plus.minus chevron.r plus.minus i chevron.l u, T^* w_plus.minus chevron.r = chevron.l u, w_plus.minus chevron.r - chevron.l u, w_plus.minus chevron.r = 0, \
    chevron.l w_+, w_- chevron.r_T &= chevron.l w_+, w_- chevron.r + chevron.l i w_+, -i w_- chevron.r = chevron.l w_+, w_- chevron.r + (-i)(-i) chevron.l w_+, w_- chevron.r = 0.
  $
  Therefore the sum $D(T) plus.o cal(K)_+ plus.o cal(K)_-$ is graph-orthogonal and hence direct.

  *(2).* Introduce the skew-Hermitian boundary form $omega(w, w') := chevron.l T^* w, w' chevron.r - chevron.l w, T^* w' chevron.r$ on $D(T^*)$. Writing $w = u + w_+ + w_-$ and $w' = u' + w'_+ + w'_-$, symmetry of $T$ and the identity $chevron.l T u, w'_plus.minus chevron.r = chevron.l u, T^* w'_plus.minus chevron.r$ cancel all terms involving $u$ or $u'$, leaving
  $ omega(w, w') = chevron.l i w_+ - i w_-, w'_+ + w'_- chevron.r - chevron.l w_+ + w_-, i w'_+ - i w'_- chevron.r = 2 i (chevron.l w_-, w'_- chevron.r - chevron.l w_+, w'_+ chevron.r). $
  A closed extension $S$ of $T$ is symmetric iff $S subset.eq T^*$ and $omega(w, w) = 0$ for all $w in D(S)$, i.e., $D(S) = D(T) plus.o M$ for a graph-closed subspace $M subset.eq cal(K)_+ plus.o cal(K)_-$ on which $||w_-|| = ||w_+||$ for every $w_+ + w_- in M$. Because $w_+ = 0 <=> w_- = 0$ on $M$, $M$ is the graph ${ w_+ + U w_+ : w_+ in D(U) }$ of an isometry $U : D(U) -> cal(K)_-$ on a closed subspace $D(U) subset.eq cal(K)_+$. Since $T^*$ restricts to $S_U$ on $D(S_U)$, $S_U(u + w_+ + U w_+) = T u + i w_+ - i U w_+$.

  Finally, $w' = u' + w'_+ + w'_- in D(S_U^*)$ iff $omega(w, w') = 0$ for all $w in D(S_U)$, i.e., $chevron.l U w_+, w'_- chevron.r = chevron.l w_+, w'_+ chevron.r$ for all $w_+ in D(U)$. If $U : cal(K)_+ -> cal(K)_-$ is unitary, this holds iff $w'_+ = U^* w'_-$, equivalently $w'_- = U w'_+$, so $D(S_U^*) = D(S_U)$ and $S_U$ is self-adjoint. Conversely, if $D(U) != cal(K)_+$ then any nonzero $z_+ in D(U)^perp inter cal(K)_+$ satisfies $omega(w, z_+) = -2 i chevron.l w_+, z_+ chevron.r = 0$, placing $z_+ in D(S_U^*) without D(S_U)$; similarly, any nonzero $z_- in op("Ran")(U)^perp inter cal(K)_-$ lies in $D(S_U^*) without D(S_U)$. Thus $S_U = S_U^*$ iff $U$ is unitary.
]

Even when a symmetric operator has non-zero deficiency indices (for example $-Delta$ on $C_c^infinity(Omega)$ for a bounded open set $Omega subset.eq RR^d$), semiboundedness selects a canonical self-adjoint extension corresponding to Dirichlet boundary conditions.

#theorem("Friedrichs extension of a semibounded operator")[
  Let $T : D(T) -> cal(H)$ be a densely defined symmetric operator bounded below by $c in RR$: $chevron.l u, T u chevron.r >= c ||u||^2$ for all $u in D(T)$. Then $T$ admits a self-adjoint extension $T_F$ satisfying $chevron.l u, T_F u chevron.r >= c ||u||^2$ for all $u in D(T_F)$. Moreover, letting $cal(H)_1$ be the completion of $D(T)$ in the norm $||u||_1 := (chevron.l u, (T + (1 - c) I) u chevron.r)^(1/2)$, $cal(H)_1$ embeds continuously into $cal(H)$ and $T_F$ is the unique self-adjoint extension of $T$ with $D(T_F) subset.eq cal(H)_1$.
] <p6-qms-thm-friedrichs>

#proof[
  Set $gamma := 1 - c$ and $T_1 := T + gamma I$, so $chevron.l u, T_1 u chevron.r >= ||u||^2$ on $D(T)$. Define the inner product $q(u, v) := chevron.l u, T_1 v chevron.r$ on $D(T)$, with norm $||u||_1 := q(u, u)^(1/2) >= ||u||$. The inclusion $D(T) -> cal(H)$ is contractive from $(D(T), ||dot.c||_1)$ to $cal(H)$ and therefore extends to a contraction $iota : cal(H)_1 -> cal(H)$. To verify injectivity of $iota$, let $(u_n)$ be a $||dot.c||_1$-Cauchy sequence in $D(T)$ with $||u_n|| -> 0$. For fixed $m$,
  $ ||u_m||_1^2 = q(u_m, u_m - u_n) + q(u_m, u_n) = q(u_m, u_m - u_n) + chevron.l T_1 u_m, u_n chevron.r. $
  Letting $n -> infinity$ eliminates $chevron.l T_1 u_m, u_n chevron.r$ and yields $||u_m||_1^2 <= ||u_m||_1 lim sup_(n -> infinity) ||u_m - u_n||_1$. Letting $m -> infinity$ shows $||u_m||_1 -> 0$, so $iota$ is injective and we identify $cal(H)_1$ with a subspace of $cal(H)$.

  For each $f in cal(H)$, the conjugate-linear functional $v |-> chevron.l v, f chevron.r$ satisfies $|chevron.l v, f chevron.r| <= ||v|| dot.c ||f|| <= ||v||_1 ||f||$ on $cal(H)_1$. By the Riesz representation theorem (#part-ref(<co4-u4-sec-hilbert>, [Part VI, Ch. 8])), there is a unique $u = B f in cal(H)_1$ such that $q(v, B f) = chevron.l v, f chevron.r$ for all $v in cal(H)_1$. Then $||B f|| <= ||B f||_1 <= ||f||$, and $B$ is injective because $B f = 0$ implies $chevron.l v, f chevron.r = 0$ for all $v in D(T)$, hence $f = 0$. Furthermore $chevron.l g, B f chevron.r = q(B g, B f) = overline(q(B f, B g)) = chevron.l B g, f chevron.r$, so $B in cal(B)(cal(H))$ is bounded, self-adjoint, and injective, hence has dense range.

  Define $T_(F,1) := B^(-1)$ on $D(T_F) := op("Ran")(B) subset.eq cal(H)_1$. A vector $u$ belongs to $D(T_(F,1)^*)$ with $T_(F,1)^* u = g$ iff $chevron.l f, u chevron.r = chevron.l T_(F,1) B f, u chevron.r = chevron.l B f, g chevron.r = chevron.l f, B g chevron.r$ for all $f in cal(H)$, i.e., iff $u = B g in D(T_F)$. Hence $T_(F,1)$ is self-adjoint. For $u in D(T)$ and $v in D(T)$, $q(v, u) = chevron.l v, T_1 u chevron.r$, which extends to all $v in cal(H)_1$ by density; thus $u = B(T_1 u)$, proving $T_1 subset.eq T_(F,1)$. Setting $T_F := T_(F,1) - gamma I$ yields a self-adjoint extension of $T$ with $chevron.l u, T_F u chevron.r = ||u||_1^2 - gamma ||u||^2 >= c ||u||^2$ for all $u in D(T_F)$. If $tilde(T)$ is any other self-adjoint extension with $D(tilde(T)) subset.eq cal(H)_1$, then for $u in D(tilde(T))$ and $v in D(T)$ we have $q(v, u) = chevron.l T_1 v, u chevron.r = chevron.l v, (tilde(T) + gamma I) u chevron.r$, hence $u = B((tilde(T) + gamma I) u) in D(T_F)$; thus $tilde(T) subset.eq T_F$, and self-adjointness of both forces $tilde(T) = T_F$.
]

The Friedrichs construction generalizes to the *first representation theorem*: every densely defined, closed, semibounded symmetric quadratic form $q$ determines a unique semibounded self-adjoint operator $A$ with $D(A) subset.eq Q(q)$ and $q(u, v) = chevron.l u, A v chevron.r$ on $Q(q) times D(A)$. When a potential $V$ is added to a known self-adjoint Hamiltonian $A$ (such as $-Delta$), perturbation theory often preserves the exact operator domain.

#definition("Relatively bounded perturbation")[
  Let $A$ and $V$ be linear operators on $cal(H)$ with $D(A) subset.eq D(V)$. We say that $V$ is *$A$-bounded* if there exist constants $a, b >= 0$ such that
  $ ||V u|| <= a ||A u|| + b ||u|| quad "for all " u in D(A). $
  The infimum of all admissible constants $a$ is the *$A$-bound* (or *relative bound*) of $V$ with respect to $A$.
] <p6-qms-def-rel-bound>

#theorem("Kato\u{2013}Rellich theorem")[
  Suppose $A$ is self-adjoint, $V$ is symmetric, and $V$ is $A$-bounded with relative bound $a < 1$. Then $H := A + V$ is self-adjoint on $D(H) = D(A)$ and essentially self-adjoint on every core of $A$. Moreover, if $A >= c I$ for some $c in RR$, then $H$ is bounded below.
] <p6-qms-thm-kato-rellich>

#proof[
  Choose $a in [0, 1)$ and $b >= 0$ with $||V u|| <= a ||A u|| + b ||u||$ for all $u in D(A)$. For every $mu > 0$, self-adjointness of $A$ implies that $A plus.minus i mu : D(A) -> cal(H)$ are bijections and, for $v in cal(H)$ and $u := (A plus.minus i mu)^(-1) v$,
  $ ||A u||^2 + mu^2 ||u||^2 = ||(A plus.minus i mu) u||^2 = ||v||^2. $
  Hence $||A (A plus.minus i mu)^(-1)|| <= 1$ and $||(A plus.minus i mu)^(-1)|| <= mu^(-1)$, which gives
  $ ||V (A plus.minus i mu)^(-1) v|| <= a ||A (A plus.minus i mu)^(-1) v|| + b ||(A plus.minus i mu)^(-1) v|| <= (a + b / mu) ||v||. $
  Pick $mu > b / (1 - a)$ so that $||V (A plus.minus i mu)^(-1)|| < 1$. By the Neumann series, $I + V (A plus.minus i mu)^(-1)$ is a bounded bijection on $cal(H)$. On $D(A)$,
  $ A + V plus.minus i mu = (I + V (A plus.minus i mu)^(-1)) (A plus.minus i mu), $
  a composition of bijections, so $op("Ran")(A + V plus.minus i mu) = cal(H)$. Since $H = A + V$ is symmetric on $D(A)$, let $y in D(H^*)$ and choose $x in D(A)$ with $(H + i mu) x = (H^* + i mu) y$. For every $z in D(A)$, $chevron.l (H - i mu) z, y - x chevron.r = chevron.l z, (H^* + i mu)(y - x) chevron.r = 0$; since $op("Ran")(H - i mu) = cal(H)$, we obtain $y = x in D(A)$, proving $H = H^*$.

  For any $u in D(A)$, the relative bound gives $(1 - a) ||A u|| - b ||u|| <= ||H u|| <= (1 + a) ||A u|| + b ||u||$, so the graph norms of $A$ and $H$ are equivalent on $D(A)$; hence any core of $A$ is also a core of $H$. Finally, if $A >= c I$, write $A_0 := A - c I >= 0$; then $||V u|| <= a ||A_0 u|| + (b + a |c|) ||u||$. For $lambda > 0$, the spectral theorem for $A_0 >= 0$ gives $||A_0 (A_0 + lambda)^(-1)|| <= 1$ and $||(A_0 + lambda)^(-1)|| <= lambda^(-1)$, so $||V (A_0 + lambda)^(-1)|| < 1$ whenever $lambda > lambda_0 := (b + a |c|) / (1 - a)$. Thus $H + lambda - c = (I + V (A_0 + lambda)^(-1))(A_0 + lambda)$ is bijective for all $lambda > lambda_0$, placing $(-infinity, c - lambda_0)$ in the resolvent set of $H$ and yielding $H >= (c - lambda_0) I$.
]

The flagship application of Kato--Rellich is Kato's 1951 proof of the self-adjointness of atomic Hamiltonians, starting with the hydrogen atom $H = -Delta - Z / |x|$ on $L^2(RR^3)$ (in units where $planck = 1$ and $2 m = 1$, with nuclear charge $Z > 0$).

#lemma("Hardy\u{2019}s inequality and the Coulomb bound in " + $RR^3$)[
  For every $u in H^1(RR^3)$ (Sobolev space as in #part-ref(<cha-c06-sec-sobolev>, [Part VII, Ch. 6])),
  $ integral_(RR^3) (|u(x)|^2) / (|x|^2) dif x <= 4 integral_(RR^3) |nabla u(x)|^2 dif x, quad integral_(RR^3) (|u(x)|^2) / (|x|) dif x <= ||u||_2 ||nabla u||_2. $
  Consequently, the Coulomb potential $V(x) = -Z / |x|$ is $(-Delta)$-bounded on $H^2(RR^3)$ with relative bound $0$.
] <p6-qms-lem-hardy>

#proof[
  Let $u in C_c^infinity(RR^3)$. On $RR^3 without {0}$, direct differentiation gives $nabla dot.c (x / |x|^2) = 3 / |x|^2 - 2 |x|^2 / |x|^4 = 1 / |x|^2$ and $nabla dot.c (x / |x|) = 3 / |x| - |x|^2 / |x|^3 = 2 / |x|$. Integrate $nabla dot.c (|u|^2 x / |x|^2)$ over $RR^3 without B_epsilon(0)$; the boundary integral on $partial B_epsilon(0)$ is bounded by $4 pi epsilon^2 dot.c epsilon^(-1) ||u||_infinity^2 = O(epsilon) -> 0$ as $epsilon -> 0$. By the divergence theorem and $nabla(|u|^2) = 2 op("Re")(overline(u) nabla u)$,
  $ 0 = integral_(RR^3) (|u|^2) / (|x|^2) dif x + 2 op("Re") integral_(RR^3) (overline(u)) / (|x|) (x / |x| dot.c nabla u) dif x. $
  Cauchy--Schwarz gives $||u / |x|||_2^2 <= 2 ||u / |x|||_2 ||nabla u||_2$, hence $||u / |x|||_2 <= 2 ||nabla u||_2$. Applying the same divergence calculation to $|u|^2 x / |x|$ (whose boundary flux on $partial B_epsilon(0)$ is $O(epsilon^2)$) gives
  $ 2 integral_(RR^3) (|u|^2) / (|x|) dif x = -2 op("Re") integral_(RR^3) overline(u) (x / |x| dot.c nabla u) dif x <= 2 ||u||_2 ||nabla u||_2. $
  Both inequalities extend to all $u in H^1(RR^3)$ by density of $C_c^infinity(RR^3)$ in $H^1(RR^3)$ and Fatou's lemma.

  Now let $u in H^2(RR^3)$ and $delta > 0$. Integration by parts (or Plancherel) yields $||nabla u||_2^2 = chevron.l u, -Delta u chevron.r <= ||u||_2 ||-Delta u||_2$. Combining Hardy's inequality with the arithmetic--geometric mean inequality $2 sqrt(X Y) <= delta X + delta^(-1) Y$ gives
  $ ||(-Z / |x|) u||_2 <= 2 |Z| ||nabla u||_2 <= 2 |Z| ||u||_2^(1/2) ||-Delta u||_2^(1/2) <= (delta |Z|) ||-Delta u||_2 + (|Z| / delta) ||u||_2. $
  Since $delta > 0$ is arbitrary, the $(-Delta)$-bound of $-Z / |x|$ is $0$.
]

#corollary("Essential self-adjointness and ground-state bound for hydrogen")[
  The hydrogen Hamiltonian $H = -Delta - Z / |x|$ is self-adjoint on $D(H) = H^2(RR^3)$, essentially self-adjoint on $C_c^infinity(RR^3)$ and on $cal(S)(RR^3)$, and satisfies the sharp lower bound $H >= -(Z^2 / 4) I$.
] <p6-qms-cor-hydrogen-esa>

#proof[
  By Fourier analysis (#part-ref(<cha-noteA>, [Part VII, Extended Note on spectral PDE])), $-Delta$ is self-adjoint on $H^2(RR^3)$ with cores $C_c^infinity(RR^3)$ and $cal(S)(RR^3)$. Since $-Z / |x|$ is real-valued (hence symmetric on $H^2(RR^3)$) and $(-Delta)$-bounded with relative bound $0 < 1$ by @p6-qms-lem-hardy, @p6-qms-thm-kato-rellich yields self-adjointness on $H^2(RR^3)$ and essential self-adjointness on both cores. For $u in H^2(RR^3)$, the second inequality in @p6-qms-lem-hardy gives
  $ chevron.l u, H u chevron.r = ||nabla u||_2^2 - Z integral_(RR^3) (|u|^2) / (|x|) dif x >= ||nabla u||_2^2 - Z ||u||_2 ||nabla u||_2 = (||nabla u||_2 - (Z / 2) ||u||_2)^2 - (Z^2 / 4) ||u||_2^2 >= -(Z^2 / 4) ||u||_2^2. $
  Equality holds for the normalized ground state $u_0(x) = (Z^3 / (8 pi))^(1/2) e^(-(Z / 2) |x|) in H^2(RR^3)$.
]

To determine the complete spectrum of $H$, we separate the spectrum $sigma(A)$ of a self-adjoint operator $A$ into its *discrete spectrum* $sigma_"disc"(A)$ (isolated eigenvalues of finite multiplicity) and its *essential spectrum* $sigma_"ess"(A) := sigma(A) without sigma_"disc"(A)$.

#theorem("Weyl\u{2019}s essential spectrum theorem and the min--max principle")[
  Let $A$ and $B$ be self-adjoint operators on $cal(H)$.
  + *(Weyl's criterion and stability)* A point $lambda in RR$ lies in $sigma_"ess"(A)$ iff there exists a *Weyl sequence* $(u_n)$ in $D(A)$ with $||u_n|| = 1$, $u_n -> 0$ weakly, and $||(A - lambda) u_n|| -> 0$. If $(A - z)^(-1) - (B - z)^(-1)$ is compact for some $z in rho(A) inter rho(B)$ (in particular, if $B = A + V$ is $A$-bounded with relative bound $< 1$ and $V (A - z)^(-1)$ is compact), then $sigma_"ess"(A) = sigma_"ess"(B)$.
  + *(Courant--Fischer--Weyl min--max principle)* Suppose $H$ is self-adjoint and bounded below, with closed quadratic form $q_H$ on form domain $Q(H)$ and $Sigma := inf sigma_"ess"(H)$ (with $Sigma = +infinity$ if $sigma_"ess"(H) = emptyset$). Define
    $ mu_k(H) := sup_(M subset.eq cal(H), dim M <= k - 1) inf_(u in Q(H) inter M^perp, ||u|| = 1) q_H(u, u) quad (k >= 1). $
    Then either $mu_k(H) < Sigma$, in which case $mu_k(H)$ is the $k$-th eigenvalue of $H$ below $Sigma$ (counted with multiplicity), or $mu_k(H) = Sigma$, in which case $H$ has at most $k - 1$ eigenvalues strictly below $Sigma$.
] <p6-qms-thm-weyl-minmax>

#proof[
  *(2, Min--max principle).* Let $E_H$ be the spectral projection-valued measure of $H$ (#part-ref(<co4-xc-sec-spectral-thm>, [Part VI, Extended Note on spectral theory])). We show that $mu_k(H) = lambda_k := inf { lambda in RR : dim op("Ran")(E_H((-infinity, lambda])) >= k }$. First, if $lambda in RR$ satisfies $dim op("Ran")(E_H((-infinity, lambda])) >= k$, then for every subspace $M$ with $dim M <= k - 1$ the intersection $op("Ran")(E_H((-infinity, lambda])) inter M^perp$ contains a unit vector $u$; since $H$ is bounded below, $u in D(H) subset.eq Q(H)$ and $q_H(u, u) = integral_(-infinity)^lambda t dif chevron.l u, E_H(t) u chevron.r <= lambda$. Taking the infimum over $u$ and supremum over $M$ yields $mu_k(H) <= lambda$, hence $mu_k(H) <= lambda_k$. Conversely, if $lambda < lambda_k$, then $M_0 := op("Ran")(E_H((-infinity, lambda]))$ has $dim M_0 <= k - 1$. Every unit vector $u in Q(H) inter M_0^perp$ has spectral measure supported in $(lambda, infinity)$, so $q_H(u, u) >= lambda$. Hence $mu_k(H) >= lambda$, and letting $lambda -> lambda_k^-$ gives $mu_k(H) = lambda_k$. Because $Sigma = inf { lambda in RR : dim op("Ran")(E_H((-infinity, lambda])) = infinity }$, the dichotomy for $mu_k(H)$ follows immediately.
]

#proof-sketch[
  *(1, Weyl's theorem).* Weyl's criterion follows directly from the spectral theorem by selecting orthonormal vectors inside shrinking spectral projections $E_A((lambda - 1/n, lambda + 1/n))$ when $lambda in sigma_"ess"(A)$. For stability under compact resolvent difference, set $R_A(w) := (A - w)^(-1)$ and $R_B(w) := (B - w)^(-1)$. From the first resolvent identity, $R_A(i) - R_B(i) = (I + (i - z) R_B(i))(R_A(z) - R_B(z))(I + (i - z) R_A(i))$, so compactness at any $z in rho(A) inter rho(B)$ transfers to $z = i$. Now write $R_A := R_A(i)$ and $R_B := R_B(i)$. If $(u_n)$ in $D(A)$ is a Weyl sequence for $A$ at $lambda$, then $(R_A - (lambda - i)^(-1)) u_n = -(lambda - i)^(-1) R_A (A - lambda) u_n -> 0$, so $(u_n)$ is a Weyl sequence for $R_A$ at $(lambda - i)^(-1)$. Conversely, if $(u_n)$ is a Weyl sequence for $R_A$ at $(lambda - i)^(-1)$, then $v_n := (lambda - i) R_A u_n in D(A)$ satisfies $v_n - u_n = (lambda - i)(R_A - (lambda - i)^(-1)) u_n -> 0$ (so $||v_n|| -> 1$ and $v_n -> 0$ weakly) and $(A - lambda) v_n = -(lambda - i)^2 (R_A - (lambda - i)^(-1)) u_n -> 0$; normalizing $w_n := v_n / ||v_n||$ produces a Weyl sequence for $A$ at $lambda$. If $R_A - R_B$ is compact and $u_n -> 0$ weakly, then $(R_A - R_B) u_n -> 0$ strongly, so $R_A$ and $R_B$ have identical Weyl sequences at $(lambda - i)^(-1)$ (equivalently, $R_A - (lambda - i)^(-1)$ and $R_B - (lambda - i)^(-1)$ share Fredholmness by #part-ref(<co4-xc-sec-fredholm>, [Part VI, Extended Note on Fredholm operators])). When $B = A + V$ has relative bound $< 1$, $R_B(z) - R_A(z) = -R_B(z) V R_A(z)$ gives compactness from compactness of $V R_A(z)$.
]

#proposition("Complete spectrum of the hydrogen Hamiltonian")[
  For $H = -Delta - Z / |x|$ on $L^2(RR^3)$ with $Z > 0$:
  + $sigma_"ess"(H) = [0, infinity)$.
  + The discrete spectrum consists precisely of the eigenvalues
    $ E_n = -(Z^2) / (4 n^2) quad (n = 1, 2, 3, ...), $
    where $E_n$ has exact multiplicity $n^2$.
] <p6-qms-prop-hydrogen-spectrum>

#proof[
  *(1).* For $R > 0$, split $V = V_1 + V_2$ with $V_1 = V dot.c 1_(|x| <= R) in L^2(RR^3)$ and $||V_2||_infinity = Z / R$. The operator $V_1 (-Delta + 1)^(-1)$ has integral kernel $V_1(x) G(x - y)$, where $hat(G)(xi) = (4 pi^2 |xi|^2 + 1)^(-1) in L^2(RR^3)$, so $||V_1 (-Delta + 1)^(-1)||_"HS" = ||V_1||_2 ||G||_2 < infinity$. Thus $V_1 (-Delta + 1)^(-1)$ is Hilbert--Schmidt and hence compact. Since $||V_2 (-Delta + 1)^(-1)|| <= Z / R -> 0$ as $R -> infinity$, $V (-Delta + 1)^(-1)$ is a norm limit of compact operators, hence compact. By @p6-qms-thm-weyl-minmax(1), $sigma_"ess"(H) = sigma_"ess"(-Delta) = [0, infinity)$.

  *(2).* Decomposing in spherical harmonics $L^2(RR^3) tilde.equiv plus.o.big_(l = 0)^infinity plus.o.big_(m = -l)^l L^2((0, infinity), dif r) times.o CC Y_(l m)$ via the unitary radial map $u(r) = r R(r)$ reduces $H$ to the orthogonal direct sum of the self-adjoint radial Hamiltonians
  $ h_l = -(dif^2) / (dif r^2) + (l (l + 1)) / (r^2) - Z / r quad "on " L^2(0, infinity), $
  each appearing with angular multiplicity $2 l + 1$, where $h_l$ is the Friedrichs extension from $C_c^infinity(0, infinity)$ with form domain $Q(h_l) = H_0^1(0, infinity)$ (by the 1D Hardy bound $||u / r||_2 <= 2 ||u'||_2$ on $H_0^1(0, infinity)$, $u / r in L^2$ holds automatically; for $l = 0$ this encodes $u(0) = 0$ inherited from $H^2(RR^3)$, while for $l >= 1$ the operator is limit-point at $r = 0$). Let $W_l(r) := -(l + 1) / r + Z / (2 (l + 1))$, and define $A_l$ as the closure of $A_(l, 0) := dif / (dif r) + W_l(r)$ from $C_c^infinity(0, infinity)$. On $C_c^infinity(0, infinity)$, $W_l'(r) = (l + 1) / r^2$ and $W_l(r)^2 = (l + 1)^2 / r^2 - Z / r + Z^2 / (4 (l + 1)^2)$ yield
  $ ||A_(l, 0) u||_2^2 = chevron.l u, (h_l + (Z^2) / (4 (l + 1)^2)) u chevron.r, quad ||(-dif / (dif r) + W_l) u||_2^2 = chevron.l u, (h_(l + 1) + (Z^2) / (4 (l + 1)^2)) u chevron.r. $
  Because $||u / r||_2 <= 2 ||u'||_2$, the graph norm of $A_(l, 0)$ is equivalent to the $H^1$-norm on $C_c^infinity(0, infinity)$, so $D(A_l) = H_0^1(0, infinity) = Q(h_l)$. For the adjoint $A_l^*$, any $v in D(A_l^*)$ satisfies $f := v' + ((l + 1) / r) v = (Z / (2 (l + 1))) v - A_l^* v in L^2(0, infinity)$; thus $(r^(l + 1) v)' = r^(l + 1) f$, and $v in L^2(0, 1)$ with $l + 1 >= 1$ forces $lim_(r -> 0) r^(l + 1) v(r) = 0$, giving $v(r) = r^(-(l + 1)) integral_0^r s^(l + 1) f(s) dif s$. By Minkowski's integral inequality, $||v / r||_2 <= (2 / (2 l + 3)) ||f||_2 < infinity$, whence $v' in L^2$ and $v(0) = 0$; hence $D(A_l^*) = H_0^1(0, infinity) = Q(h_(l + 1))$. Since $C_c^infinity(0, infinity)$ is a form core for $h_l$ and $h_(l + 1)$, the first representation theorem yields the exact self-adjoint operator identities
  $ A_l^* A_l = h_l + (Z^2) / (4 (l + 1)^2), quad A_l A_l^* = h_(l + 1) + (Z^2) / (4 (l + 1)^2). $
  Immediately $h_l >= -Z^2 / (4 (l + 1)^2)$ for all $l >= 0$. Moreover, $ker(h_l + Z^2 / (4 (l + 1)^2)) = ker(A_l^* A_l) = ker(A_l)$ is the solution space in $H_0^1(0, infinity)$ of the first-order ODE $u' + W_l u = 0$, which is one-dimensional and spanned by $u_(l, l + 1)(r) := r^(l + 1) exp(-Z r / (2 (l + 1)))$. Hence $E_(l + 1) = -Z^2 / (4 (l + 1)^2)$ is a simple eigenvalue of $h_l$.

  For any closed densely defined operator $A$, $A^* A$ and $A A^*$ share all nonzero eigenvalues with equal multiplicities (intertwined isomorphically on eigenspaces by $A$ and $A^*$). Applying this to $A_l$ shows that $h_l$ and $h_(l + 1)$ have the exact same eigenvalues and multiplicities on $(-Z^2 / (4 (l + 1)^2), infinity)$. Descending from the ground state of $h_(n - 1)$ via $A_l^* dots.c A_(n - 2)^*$ (for $l < n - 1$) constructs an eigenfunction of $h_l$ at $E_n = -Z^2 / (4 n^2)$ for every $0 <= l <= n - 1$. Conversely, if $h_l$ had any eigenvalue $E in (-Z^2 / (4 n^2), -Z^2 / (4 (n + 1)^2))$ with $l < n$, applying $A_(n - 1) dots.c A_l$ would yield an eigenvalue $E < -Z^2 / (4 (n + 1)^2)$ of $h_n$, contradicting $h_n >= -Z^2 / (4 (n + 1)^2)$. Hence the negative eigenvalues of $h_l$ are precisely ${ E_n : n >= l + 1 }$, each simple, and the total multiplicity of $E_n$ in $L^2(RR^3)$ is $sum_(l = 0)^(n - 1) (2 l + 1) = n^2$.
]

#key-idea[
  Even without an explicit algebraic factorization, @p6-qms-thm-weyl-minmax(2) proves that any attractive potential with $inf sigma_"ess"(H) = 0$ (e.g., $V(x) -> 0$ as $|x| -> infinity$) and $V(x) <= -c |x|^(-alpha)$ ($c > 0$, $0 < alpha < 2$) for large $|x|$ supports infinitely many negative bound states: dilated smooth trial bumps $u_R(x) = R^(-3/2) phi(x / R)$ supported on disjoint dyadic shells have kinetic energy $O(R^(-2))$ and potential energy $-Omega(R^(-alpha))$, making $chevron.l u_R, H u_R chevron.r < 0 = inf sigma_"ess"(H)$ for all sufficiently large $R$.
] <p6-qms-key-inf-bound>

== The Stone--von Neumann Theorem and the Weyl CCR Algebra <p6-qms-sec-stone-vn>

In canonical quantization of $d$ degrees of freedom, the position and momentum observables $Q_1, ..., Q_d$ and $P_1, ..., P_d$ satisfy the *Heisenberg canonical commutation relations (CCR)*:
$ [Q_j, P_k] = i planck delta_(j k) I, quad [Q_j, Q_k] = [P_j, P_k] = 0 quad (1 <= j, k <= d). $
A three-line algebraic obstruction (Wintner--Wielandt) shows that no pair of *bounded* operators can satisfy $[Q, P] = i planck I$: induction gives $[Q, P^n] = i n planck P^(n - 1)$, so $n planck ||P^(n - 1)|| <= 2 ||Q|| dot.c ||P|| dot.c ||P^(n - 1)||$; since $P^(n - 1) = 0$ would imply $P^(n - 2) = 0$ and inductively $I = 0$, dividing by $||P^(n - 1)|| > 0$ yields $n planck <= 2 ||Q|| dot.c ||P||$ for all $n >= 1$, impossible. Thus $Q$ and $P$ cannot both be bounded (indeed, on $L^2([0, 1])$ bounded $Q = x$ and periodic $P = -i dif / (dif x)$ satisfy $[Q, P] = i$ on $C_c^infinity(0, 1)$, whereas under the regular Weyl relations below, unitary spectral shifts force both $Q_j$ and $P_k$ to be unbounded), so domain pathologies arise unless the CCR are formulated in exponentiated unitary form.

#definition("Weyl relations and Weyl " + $C^*$ + "-algebra")[
  Let $planck > 0$ and $d >= 1$. A *regular representation of the Weyl CCR* on a Hilbert space $cal(H)$ is a pair of strongly continuous unitary representations $a |-> U(a)$ and $b |-> V(b)$ of $(RR^d, +)$ satisfying the *Weyl commutation relations*
  $ U(a) V(b) = e^(-i planck a dot.c b) V(b) U(a) quad (a, b in RR^d). $
  Setting $W(a, b) := e^((i planck / 2) a dot.c b) U(a) V(b)$ gives unitary operators satisfying $W(a, b)^* = W(-a, -b)$ and
  $ W(a, b) W(a', b') = e^((i planck / 2) (a' dot.c b - a dot.c b')) W(a + a', b + b'). $
  The *Schr#("\u{00F6}")dinger representation* on $L^2(RR^d)$ is defined by $(U_"Sch"(a) psi)(x) = e^(i a dot.c x) psi(x)$ and $(V_"Sch"(b) psi)(x) = psi(x + planck b)$, with Stone generators $(Q_j psi)(x) = x_j psi(x)$ and $(P_j psi)(x) = -i planck partial_(x_j) psi(x)$. More generally, for any real symplectic vector space $(E, sigma)$, the *Weyl $C^*$-algebra* $cal(W)(E, sigma)$ is the unique (up to isomorphism) simple $C^*$-algebra generated by unitaries ${ W(z) : z in E }$ satisfying $W(z) W(z') = e^((i / 2) sigma(z, z')) W(z + z')$.
] <p6-qms-def-weyl>

One might hope that if self-adjoint operators $Q, P$ satisfy $[Q, P] = i planck I$ on a common invariant core $D$, then their Stone unitary groups $e^(i a Q)$ and $e^(i b P)$ automatically satisfy the Weyl relations. A celebrated construction due to Edward Nelson (1959) shows that this fails dramatically.

#proposition("Nelson\u{2019}s counterexample: algebraic CCR without Weyl exponentiation")[
  There exist a separable Hilbert space $cal(H)$, two self-adjoint operators $Q$ and $P$ on $cal(H)$, and a dense linear subspace $D subset.eq D(Q) inter D(P)$ such that:
  + $D$ is invariant under both $Q$ and $P$, and $D$ is a core for $Q$ and a core for $P$;
  + $[Q, P] psi = i psi$ for all $psi in D$;
  + nevertheless, $e^(i a Q) e^(i b P) != e^(-i a b) e^(i b P) e^(i a Q)$ for $(a, b) = (2, 2)$, so $(Q, P)$ does not integrate to a Weyl representation and is not unitarily equivalent to a direct sum of Schr#("\u{00F6}")dinger representations.
] <p6-qms-prop-nelson>

#proof[
  Let $M$ be the flat two-sheeted Riemannian covering of $RR^2 without {0}$, formed by slitting two copies of $RR^2 without {0}$ along the positive half-axis $Gamma := (0, infinity) times {0}$ and gluing the upper edge of sheet $1$ to the lower edge of sheet $2$ and vice versa. Let $cal(H) := L^2(M, dif x dif y)$ and $D := C_c^infinity(M)$ (smooth functions supported on compact subsets of $M$, hence vanishing in a neighborhood of the branch point $0$). On $D$, define the symmetric operators
  $ P := -i partial_x, quad Q := x - i partial_y, $
  where $(x, y) : M -> RR^2 without {0}$ is the covering projection. Clearly $D$ is invariant under both $P$ and $Q$, and on $D$ we have $[Q, P] = [x, -i partial_x] + [-i partial_y, -i partial_x] = i I$.

  Every horizontal line $y = y_0 != 0$ avoids $Gamma$ and consists of two disjoint complete lines isomorphic to $RR$. Every vertical line $x = x_0 < 0$ likewise consists of two copies of $RR$, while every vertical line $x = x_0 > 0$ crosses $Gamma$ smoothly from sheet $1$ ($y < 0$) to sheet $2$ ($y > 0$) and from sheet $2$ ($y < 0$) to sheet $1$ ($y > 0$), again forming two disjoint complete lines. Hence horizontal translation $T_x^s$ and vertical translation $T_y^t$ define measure-preserving flows almost everywhere on $M$, inducing strongly continuous unitary groups
  $ (e^(i s P) psi)(p) = psi(T_x^s(p)), quad (e^(i t Q) psi)(p) = e^(i t x(p)) psi(T_y^t(p)). $
  The dense subspace $C_c^infinity(M without {y = 0}) subset.eq D$ is invariant under $e^(i s P)$ for all $s in RR$ and therefore forms a core for $P$; similarly $C_c^infinity(M without {x = 0}) subset.eq D$ is invariant under $e^(i t Q)$ and forms a core for $Q$. Thus $D$ is a common invariant core for the self-adjoint closures of $P$ and $Q$.

  Now compare $(e^(2 i Q) e^(2 i P) psi)(p) = e^(2 i x(p)) psi(T_x^2(T_y^2(p)))$ with $e^(-4 i) (e^(2 i P) e^(2 i Q) psi)(p) = e^(2 i x(p)) psi(T_y^2(T_x^2(p)))$ at $p = (-1, -1)$ on sheet $1$. Moving vertically first gives $T_y^2(p) = (-1, 1)$ on sheet $1$ (avoiding $Gamma$) and then $T_x^2(T_y^2(p)) = (1, 1)$ on sheet $1$. Moving horizontally first gives $T_x^2(p) = (1, -1)$ on sheet $1$, and then $T_y^2(T_x^2(p))$ crosses $Gamma$ and lands at $(1, 1)$ on sheet $2$. Choosing a nonzero $psi in C_c^infinity(M)$ supported in a small ball around $(1, 1)$ on sheet $1$, $e^(2 i Q) e^(2 i P) psi$ is nonzero near $(-1, -1)$ on sheet $1$ whereas $e^(-4 i) e^(2 i P) e^(2 i Q) psi$ vanishes identically there. Hence the Weyl relation fails.
]

Nelson's analytic vector theorem shows why the obstruction occurs: in @p6-qms-prop-nelson, the operator $Q^2 + P^2$ is not essentially self-adjoint on $D$. Once the exponentiated Weyl relations are imposed, finite-dimensional quantum mechanics becomes rigid.

#theorem("Stone\u{2013}von Neumann uniqueness theorem")[
  Let $d < infinity$ and let $(U, V)$ be a regular representation of the Weyl CCR on a separable Hilbert space $cal(H)$. Then $cal(H)$ decomposes into an orthogonal direct sum $cal(H) = plus.o.big_alpha cal(H)_alpha$ of closed $(U, V)$-invariant subspaces such that the restriction of $(U, V)$ to each $cal(H)_alpha$ is unitarily equivalent to the Schr#("\u{00F6}")dinger representation on $L^2(RR^d)$. In particular, every irreducible regular Weyl representation is unitarily equivalent to the Schr#("\u{00F6}")dinger representation.
] <p6-qms-thm-stone-vn>

#proof-sketch[
  Rescaling $b |-> planck^(-1) b$, we assume $planck = 1$. Let $W(a, b) = e^((i / 2) a dot.c b) U(a) V(b)$ and define the bounded operator $P_0 in cal(B)(cal(H))$ as the vector-wise Bochner (equivalently, weak operator) integral
  $ P_0 := (2 pi)^(-d) integral_(RR^(2 d)) e^(-(|a|^2 + |b|^2) / 4) W(a, b) dif a dif b. $
  Because $W(a, b)^* = W(-a, -b)$ and the Gaussian weight is even and real, $P_0^* = P_0$. Applying the Weyl multiplication law and Fubini's theorem to $P_0 W(u, v) P_0$, a direct evaluation of the resulting $2 d$-dimensional Gaussian integral (see Reed--Simon, Vol. I, Thm. VIII.14, or Hall, Ch. 14) yields the fundamental identity
  $ P_0 W(u, v) P_0 = e^(-(|u|^2 + |v|^2) / 4) P_0 quad "for all " u, v in RR^d. $
  Setting $u = v = 0$ shows $P_0^2 = P_0$, so $P_0$ is an orthogonal projection. Moreover, $P_0 != 0$ whenever $cal(H) != {0}$: if $P_0 = 0$, then for every $x, y in cal(H)$ and $u, v in RR^d$,
  $ 0 = chevron.l x, W(u, v) P_0 W(-u, -v) y chevron.r = (2 pi)^(-d) integral_(RR^(2 d)) e^(i (v dot.c a - u dot.c b)) e^(-(|a|^2 + |b|^2) / 4) chevron.l x, W(a, b) y chevron.r dif a dif b. $
  By injectivity of the Fourier transform on $L^1(RR^(2 d))$ (#part-ref(<cha-c05-sec-schwartz>, [Part VII, Ch. 5])), $chevron.l x, W(a, b) y chevron.r = 0$ for all $a, b$, contradicting $W(0, 0) = I$.

  Choose an orthonormal basis ${ e_alpha }$ of $op("Ran")(P_0)$ and set $cal(H)_alpha := overline(op("span"){ W(a, b) e_alpha : a, b in RR^d })$. Using $P_0 e_alpha = e_alpha$ and the projection identity above,
  $ chevron.l W(a, b) e_alpha, W(a', b') e_beta chevron.r = e^((i / 2)(a dot.c b' - a' dot.c b)) chevron.l e_alpha, P_0 W(a' - a, b' - b) P_0 e_beta chevron.r = e^((i / 2)(a dot.c b' - a' dot.c b)) e^(-(|a' - a|^2 + |b' - b|^2) / 4) delta_(alpha beta). $
  Hence the spaces $cal(H)_alpha$ are mutually orthogonal. In the Schr#("\u{00F6}")dinger representation with normalized Gaussian ground state $phi_0(x) = pi^(-d / 4) e^(-|x|^2 / 2)$, the exact same matrix element $chevron.l phi_0, W_"Sch"(a, b) phi_0 chevron.r = e^(-(|a|^2 + |b|^2) / 4)$ holds. Moreover, $phi_0$ is cyclic for $W_"Sch"$: if $g in L^2(RR^d)$ is orthogonal to every $U_"Sch"(a) V_"Sch"(b) phi_0$, then the Fourier transform of $x |-> overline(g(x)) phi_0(x + b) in L^1(RR^d)$ vanishes for all $b$, forcing $g(x) phi_0(x + b) = 0$ a.e. and hence $g = 0$ since $phi_0 > 0$. Thus $W(a, b) e_alpha |-> W_"Sch"(a, b) phi_0$ extends to a unitary intertwining map $cal(H)_alpha -> L^2(RR^d)$. Finally, the orthogonal complement $(plus.o.big_alpha cal(H)_alpha)^perp$ is $(U, V)$-invariant and annihilated by $P_0$, so by the non-vanishing step above it equals ${0}$.
]

#remark("Failure in infinite dimensions: inequivalent Fock representations and QFT")[
  The proof of @p6-qms-thm-stone-vn breaks down completely when $d = infinity$: there is no translation-invariant Lebesgue measure on $RR^infinity$ with which to integrate $W(a, b)$ into the nonzero projection $P_0$ (whose rank equals the multiplicity, i.e., rank one when irreducible). For the infinite-mode Weyl algebra $cal(W)(ell^2_0(NN), sigma)$ over finitely supported sequences, let $cal(F)_+(ell^2(NN))$ be the standard bosonic Fock representation (#part-ref(<co4-xg-sec-fock>, [Part VI, Extended Note on Fock spaces])) with annihilation/creation operators $a_k, a_k^*$. Given any sequence $c = (c_k) in CC^NN$, the shifted field $tilde(a)_k = a_k + c_k$ defines an automorphism $alpha_c$ of the Weyl algebra, and by the Shale--Stinespring / van Hove criterion, the representation $pi_c := pi_"Fock" compose alpha_c$ is unitarily equivalent to $pi_"Fock"$ if and only if $sum_(k = 1)^infinity |c_k|^2 < infinity$. Likewise, Bogoliubov squeezing $a_k |-> cosh(r_k) a_k + sinh(r_k) a_k^*$ is unitarily implementable if and only if $sum_(k = 1)^infinity sinh^2(r_k) < infinity$. Consequently, quantum field theory admits uncountably many unitarily inequivalent irreducible representations of the same CCR algebra---underpinning spontaneous symmetry breaking, inequivalent thermal vacua, Haag's theorem (no unitary equivalence between free and interacting QFT fields), and the emergence of Type III local algebras (#part-ref(<p6-note-modular-qinfo>, [Part VI, Extended Note on modular theory])).
] <p6-qms-rem-inf-dim>

== The Trotter--Kato Formula and the Rigorous Feynman--Kac Integral <p6-qms-sec-feynman-kac>

When $H$ is bounded below (and contractive when $H >= 0$), Wick rotation $t |-> -i t$ converts the unitary Schr#("\u{00F6}")dinger group $e^(-i t H)$ into the bounded Euclidean heat semigroup $e^(-t H)$ ($t >= 0$). On Euclidean time, operator splitting meets Brownian motion to turn formal sums over histories into an exact measure-theoretic integral.

#theorem("Trotter\u{2013}Kato product formula")[
  Let $A >= 0$ and $B >= 0$ be self-adjoint operators on $cal(H)$.
  + *(Trotter, 1959)* If $A + B$ is essentially self-adjoint on $D(A) inter D(B)$ with self-adjoint closure $C := overline(A + B)$, then for every $t >= 0$ and $psi in cal(H)$,
    $ e^(-t C) psi = lim_(n -> infinity) (e^(-(t / n) A) e^(-(t / n) B))^n psi $
    (and the same strong limit holds for unitary groups $e^(-i t C) psi = lim_(n -> infinity) (e^(-i (t / n) A) e^(-i (t / n) B))^n psi$ for any $t in RR$).
  + *(Kato, 1978)* If merely the form-domain intersection $Q(A) inter Q(B)$ is dense in $cal(H)$, the strong heat-semigroup limit $e^(-t C) psi = lim_(n -> infinity) (e^(-(t / n) A) e^(-(t / n) B))^n psi$ ($t >= 0$) still holds with $C = A +_q B$, the self-adjoint operator associated to the closed quadratic form $q(u, u) = ||A^(1 / 2) u||^2 + ||B^(1 / 2) u||^2$.
] <p6-qms-thm-trotter-kato>

#proof-sketch[
  Set $F(s) := e^(-s A) e^(-s B)$ for $s >= 0$; each $F(s)$ is a contraction ($||F(s)|| <= 1$) with $F(0) = I$. For any contraction $T$ and $u in cal(H)$, comparing $T^n$ against the Poisson-averaged semigroup $e^(n (T - I)) = e^(-n) sum_(k = 0)^infinity (n^k / k!) T^k$ via $||(T^n - T^k) u|| <= |n - k| dot.c ||(T - I) u||$ and Cauchy--Schwarz gives *Chernoff's contraction estimate*:
  $ ||(T^n - e^(n (T - I))) u|| <= e^(-n) sum_(k = 0)^infinity (n^k / k!) |n - k| dot.c ||(T - I) u|| <= sqrt(n) ||(T - I) u||, $
  since the Poisson($n$) distribution has variance $n$. For $u in D(A) inter D(B)$, strong differentiability gives $s^(-1) (I - F(s)) u -> (A + B) u$ as $s -> 0^+$. Because $A + B$ is essentially self-adjoint on $D(A) inter D(B)$, $(A + B + I)(D(A) inter D(B))$ is dense in $cal(H)$, which implies strong resolvent convergence $(s^(-1)(I - F(s)) + I)^(-1) -> (C + I)^(-1)$. By the Trotter--Kato approximation theorem for $C_0$-contraction semigroups, $e^(t s^(-1)(F(s) - I)) -> e^(-t C)$ strongly as $s -> 0^+$, and applying Chernoff's estimate with $T = F(t / n)$ shows $(F(t / n)^n - e^(n (F(t / n) - I))) u -> 0$ on the core $D(A) inter D(B)$ (and hence on all of $cal(H)$ by uniform boundedness). Kato's form-sum extension studies the symmetric splitting $S(s) := e^(-(s / 2) B) e^(-s A) e^(-(s / 2) B)$ via monotone form convergence of $s^(-1)(I - S(s))$, then transfers the strong limit to the unsymmetric product via $(e^(-s A) e^(-s B))^n = e^(-s A) e^(-(s / 2) B) S(s)^(n - 1) e^(-(s / 2) B)$ (with $s = t / n$); see Reed--Simon, Vol. I, Thm. VIII.31, and Simon, *Functional Integration*, Ch. 1.
]

Recall from #part-ref(<ps-u2-sec-sde>, [Part XI, Ch. 2]) that for each $x in RR^d$, standard $d$-dimensional Brownian motion $(B_t)_(t >= 0)$ starting at $B_0 = x$ defines the *Wiener probability measure* $PP_x$ (with expectation $EE_x$) on the continuous path space $Omega_x := { omega in C([0, infinity), RR^d) : omega(0) = x }$, characterized on finite-dimensional cylinder events $0 = t_0 < t_1 < ... < t_n$ by the heat kernel $p_s(y, z) := (2 pi s)^(-d / 2) exp(-|y - z|^2 / (2 s))$ of $H_0 := -Delta / 2$:
$ PP_x(B_(t_1) in E_1, ..., B_(t_n) in E_n) = integral_(E_1) dots.c integral_(E_n) product_(j = 1)^n p_(t_j - t_(j - 1))(x_(j - 1), x_j) dif x_1 dots.c dif x_n quad (x_0 := x). $
In particular, $(e^(-t H_0) f)(x) = integral_(RR^d) p_t(x, y) f(y) dif y = EE_x[f(B_t)]$ for $f in L^2(RR^d)$.

#theorem("Rigorous Euclidean Feynman\u{2013}Kac formula")[
  Let $H_0 := -Delta / 2$ on $L^2(RR^d)$ and let $V : RR^d -> RR$ be continuous and bounded. Set $H := H_0 + V$ on $H^2(RR^d)$. Then for every $t >= 0$, every $f in L^2(RR^d)$, and almost every $x in RR^d$,
  $ (e^(-t (-Delta / 2 + V)) f)(x) = EE_x [ exp(-integral_0^t V(B_s) dif s) f(B_t) ]. $
] <p6-qms-thm-feynman-kac>

#proof[
  Adding a constant $c >= ||V||_infinity$ multiplies both sides by $e^(-c t)$, so we may assume $V >= 0$. Since $V in cal(B)(L^2(RR^d))$ is symmetric and bounded, $H = H_0 + V$ is self-adjoint on $D(H_0) = H^2(RR^d)$ by @p6-qms-thm-kato-rellich. By @p6-qms-thm-trotter-kato,
  $ e^(-t H) f = lim_(n -> infinity) (e^(-(t / n) H_0) e^(-(t / n) V))^n f quad "in " L^2(RR^d). $
  Iterating the integral kernel $p_(t / n)$ of $e^(-(t / n) H_0)$ and multiplication by $e^(-(t / n) V)$ $n$ times gives, for a.e. $x in RR^d$,
  $
    ((e^(-(t / n) H_0) e^(-(t / n) V))^n f)(x) &= integral_(RR^(n d)) (product_(j = 1)^n p_(t / n)(x_(j - 1), x_j) e^(-(t / n) V(x_j))) f(x_n) dif x_1 dots.c dif x_n \
    &= EE_x [ exp(-(t / n) sum_(j = 1)^n V(B_(j t / n))) f(B_t) ],
  $
  where $x_0 = x$. Denote this $n$-th approximant by $F_n(x)$. For every continuous path $omega in Omega_x$, the function $s |-> V(B_s(omega))$ is continuous on $[0, t]$, so its Riemann sums converge pointwise: $(t / n) sum_(j = 1)^n V(B_(j t / n)(omega)) -> integral_0^t V(B_s(omega)) dif s$. Because $V >= 0$, the integrand is dominated uniformly in $n$ by $|f(B_t)|$, and $EE_x[|f(B_t)|] = (e^(-t H_0) |f|)(x)$ lies in $L^2(RR^d)$ (hence is finite for a.e. $x$). By dominated convergence with respect to $PP_x$,
  $ lim_(n -> infinity) F_n(x) = F(x) := EE_x [ exp(-integral_0^t V(B_s) dif s) f(B_t) ] quad "for a.e. " x in RR^d. $
  Moreover, $|F_n(x)| <= (e^(-t H_0) |f|)(x) in L^2(RR^d)$ uniformly in $n$, so a second application of dominated convergence in $x$ yields $F_n -> F$ in $L^2(RR^d)$. Uniqueness of $L^2$-limits gives $e^(-t H) f = F$ almost everywhere.
]

#remark("Extension to singular potentials and Euclidean QFT")[
  Extending @p6-qms-thm-feynman-kac first from continuous to bounded measurable potentials (by mollification and dominated convergence on paths) and then to truncations $V_m := max(-m, min(m, V))$ via strong resolvent convergence together with Khasminskii's lemma (giving uniform integrability of $exp(-integral_0^t V_-(B_s) dif s)$) establishes the formula for all *Kato-class* potentials (including the three-dimensional Coulomb potential $-Z / |x|$). In particular, the positivity-improving property of $e^(-t H)$ implies via Perron--Frobenius that any ground-state eigenvalue of $H = -Delta / 2 + V$ is simple and admits a strictly positive (almost everywhere) eigenfunction. Promoting paths $B_s$ to random fields on $RR^D$ yields the Euclidean path-integral formulation of constructive QFT (#part-ref(<p11-note-qft-rg-super>, [Part XI, Extended Note on Euclidean QFT])).
] <p6-qms-rem-fk-kato>

Given the success of Wiener measure in imaginary time, it is natural to ask whether a complex countably additive Borel measure on path space represents the real-time Schr#("\u{00F6}")dinger propagator $(e^(-i t H_0) f)(x) = (2 pi i t)^(-d / 2) integral_(RR^d) e^(i |x - y|^2 / (2 t)) f(y) dif y$. Robert Cameron proved in 1960 that no such measure exists---not even after rotating slightly off the imaginary axis.

#theorem("Cameron\u{2019}s theorem: non-existence of a real-time Feynman measure")[
  Fix $t > 0$ and a complex parameter $z in CC without {0}$ with $op("Re")(z) >= 0$. Let $Omega_0 := { omega in C([0, t], RR) : omega(0) = 0 }$, and consider the formal complex Gaussian cylinder densities
  $ K_s^((z))(x, y) := (2 pi z s)^(-1 / 2) exp(-((x - y)^2) / (2 z s)) quad (s > 0). $
  If $op("Im")(z) != 0$ (in particular, for the real-time Schr#("\u{00F6}")dinger value $z = i$), then there exists *no* countably additive complex Borel measure $mu_z$ of finite total variation on $Omega_0$ whose finite-dimensional distributions on $0 = t_0 < t_1 < ... < t_n = t$ agree with $product_(j = 1)^n K_(t_j - t_(j - 1))^((z))(x_(j - 1), x_j) dif x_1 dots.c dif x_n$.
] <p6-qms-thm-cameron>

#proof[
  Suppose for contradiction that such a complex Borel measure $mu_z$ exists with finite total variation $|mu_z|(Omega_0) < infinity$. For each integer $n >= 1$, let $Pi_n : Omega_0 -> RR^n$ be the continuous evaluation map $Pi_n(omega) := (omega(t / n), omega(2 t / n), ..., omega(t))$, and let $nu_n := (Pi_n)_* mu_z$ be its pushforward measure on $RR^n$. Every Borel partition of $RR^n$ pulls back to a Borel partition of $Omega_0$, so the total variation obeys the uniform bound $|nu_n|(RR^n) <= |mu_z|(Omega_0)$ for all $n >= 1$.

  *Case 1: $op("Re")(z) = 0$, $z = i beta$ ($beta != 0$).* Already for $n = 1$, $nu_1$ would have density $K_t^((i beta))(0, y) = (2 pi i beta t)^(-1 / 2) exp(i y^2 / (2 beta t))$, which has constant modulus $(2 pi |beta| t)^(-1 / 2)$ and is not in $L^1(RR)$. Choosing continuous compactly supported cutoffs $0 <= chi_R <= 1$ equal to $1$ on $[-R, R]$ and testing against $phi_R(y) := exp(-i y^2 / (2 beta t)) chi_R(y)$ (which satisfies $||phi_R||_infinity = 1$) gives $|integral_(RR) phi_R dif nu_1| >= (2 pi |beta| t)^(-1 / 2) (2 R) -> infinity$ as $R -> infinity$, contradicting $|nu_1|(RR) <= |mu_z|(Omega_0)$.

  *Case 2: $op("Re")(z) > 0$ and $op("Im")(z) != 0$.* Write $z^(-1) = alpha - i beta$ with $alpha := op("Re")(z) / |z|^2 > 0$. Setting $Delta t := t / n$ and changing variables to the increments $y_j = x_j - x_(j - 1)$ ($x_0 = 0$), the total variation of $nu_n$ is the $L^1(RR^n)$-norm of its density:
  $ |nu_n|(RR^n) = (integral_(RR) |2 pi z Delta t|^(-1 / 2) exp(-(alpha y^2) / (2 Delta t)) dif y)^n = (sqrt((2 pi Delta t) / alpha) / sqrt(2 pi |z| Delta t))^n = (|z| / op("Re")(z))^(n / 2). $
  Since $op("Im")(z) != 0$, we have $|z| > op("Re")(z)$, hence $|nu_n|(RR^n) = (|z| / op("Re")(z))^(n / 2) -> +infinity$ exponentially as $n -> infinity$, contradicting $|nu_n|(RR^n) <= |mu_z|(Omega_0)$.
]

Thus, real-time Feynman integrals must be understood as oscillatory Fresnel functionals, analytic continuations from Euclidean Wiener integrals, or limits of finite-dimensional Trotter time-slicings---never as countably additive measures on path space.

== Mathematical Quantum Scattering Theory and Resonances <p6-qms-sec-scattering>

Bound states live in the pure-point subspace $cal(H)_"pp"(H)$ and remain spatially localized for all time. Continuous-spectrum states escape compact regions in a time-averaged sense (by the RAGE theorem, when spatial cutoffs are locally compact relative to $H$); scattering theory asks whether an interacting evolution $e^(-i t H) psi$ behaves asymptotically like a free evolution $e^(-i t H_0) phi_plus.minus$ as $t -> plus.minus infinity$. Recall from the Lebesgue decomposition (#part-ref(<ra-u07-sec-rn>, [Part VI, Ch. 9])) and the spectral theorem (#part-ref(<co4-xc-sec-spectral-thm>, [Part VI, Extended Note on spectral theory])) that any self-adjoint operator $A$ splits $cal(H) = cal(H)_"pp"(A) plus.o cal(H)_"ac"(A) plus.o cal(H)_"sc"(A)$, where $cal(H)_"ac"(A)$ consists of vectors whose spectral measure $B |-> chevron.l psi, E_A(B) psi chevron.r$ is absolutely continuous with respect to Lebesgue measure; let $P_"ac"(A)$ be the orthogonal projection onto $cal(H)_"ac"(A)$. For the free Laplacian $H_0 = -Delta$ on $L^2(RR^d)$, Fourier conjugation shows $cal(H)_"ac"(H_0) = L^2(RR^d)$ and $P_"ac"(H_0) = I$.

#definition("M\u{00F8}ller wave operators, asymptotic completeness, and scattering operator")[
  Let $H_0$ and $H$ be self-adjoint operators on $cal(H)$. The *M#("\u{00F8}")ller wave operators* are defined by the strong operator limits
  $ Omega_plus.minus = Omega_plus.minus(H, H_0) := op("s-lim")_(t -> plus.minus infinity) e^(i t H) e^(-i t H_0) P_"ac"(H_0), $
  whenever these limits exist on $cal(H)$. If $Omega_+$ and $Omega_-$ exist, the pair $(H, H_0)$ is called *asymptotically complete* if $op("Ran")(Omega_+) = op("Ran")(Omega_-) = cal(H)_"ac"(H)$ (and *strongly asymptotically complete* if in addition $cal(H)_"sc"(H) = {0}$). The *scattering operator* (or *$S$-matrix*) is $S := Omega_+^* Omega_-$.
] <p6-qms-def-wave-ops>

Physically, for $phi_- in cal(H)_"ac"(H_0)$, $psi = Omega_- phi_-$ is the interacting state that approached the incoming free wave packet $e^(-i t H_0) phi_-$ as $t -> -infinity$, since $||e^(-i t H) Omega_- phi_- - e^(-i t H_0) phi_-|| = ||e^(i t H) e^(-i t H_0) P_"ac"(H_0) phi_- - Omega_- phi_-|| -> 0$. If the same state approaches an outgoing free wave packet $e^(-i t H_0) phi_+$ ($phi_+ in cal(H)_"ac"(H_0)$) as $t -> +infinity$, then $Omega_+ phi_+ = Omega_- phi_-$, so $phi_+ = Omega_+^* Omega_- phi_- = S phi_-$.

#proposition("Partial isometry, intertwining, and unitarity of the scattering operator")[
  Suppose $Omega_plus.minus = Omega_plus.minus(H, H_0)$ exist. Then:
  + $Omega_plus.minus$ are partial isometries with initial space $cal(H)_"ac"(H_0)$ ($Omega_plus.minus^* Omega_plus.minus = P_"ac"(H_0)$) and closed ranges $op("Ran")(Omega_plus.minus) subset.eq cal(H)_"ac"(H)$.
  + *(Intertwining property)* For every $s in RR$, $e^(i s H) Omega_plus.minus = Omega_plus.minus e^(i s H_0)$. Consequently, $Omega_plus.minus(D(H_0)) subset.eq D(H)$ with $H Omega_plus.minus = Omega_plus.minus H_0$ on $D(H_0)$, and $f(H) Omega_plus.minus = Omega_plus.minus f(H_0)$ for every bounded Borel function $f$.
  + If $op("Ran")(Omega_+) = op("Ran")(Omega_-)$ (in particular, under asymptotic completeness), then the scattering operator $S = Omega_+^* Omega_-$ is unitary on $cal(H)_"ac"(H_0)$ and commutes with $H_0$: $e^(i s H_0) S = S e^(i s H_0)$ for all $s in RR$.
] <p6-qms-prop-intertwining>

#proof[
  *(1) and (2).* For every $phi in cal(H)$, unitarity of $e^(i t H)$ and $e^(-i t H_0)$ gives
  $ ||Omega_plus.minus phi|| = lim_(t -> plus.minus infinity) ||e^(i t H) e^(-i t H_0) P_"ac"(H_0) phi|| = ||P_"ac"(H_0) phi||. $
  By polarization, $Omega_plus.minus^* Omega_plus.minus = P_"ac"(H_0)$, so $Omega_plus.minus$ is an isometry on $cal(H)_"ac"(H_0)$ with closed range and vanishes on $cal(H)_"ac"(H_0)^perp$. For any $s in RR$, continuity of $e^(i s H)$ and the fact that $e^(i s H_0)$ commutes with $P_"ac"(H_0)$ give
  $ e^(i s H) Omega_plus.minus phi = lim_(t -> plus.minus infinity) e^(i (t + s) H) e^(-i (t + s) H_0) e^(i s H_0) P_"ac"(H_0) phi = Omega_plus.minus e^(i s H_0) phi, $
  substituting $tau = t + s -> plus.minus infinity$. If $phi in D(H_0)$, then Stone's theorem (#part-ref(<co4-xc-thm-stone>, [Stone's theorem])) yields
  $ lim_(s -> 0) (e^(i s H) Omega_plus.minus phi - Omega_plus.minus phi) / (i s) = Omega_plus.minus lim_(s -> 0) (e^(i s H_0) phi - phi) / (i s) = Omega_plus.minus H_0 phi, $
  so $Omega_plus.minus phi in D(H)$ and $H Omega_plus.minus phi = Omega_plus.minus H_0 phi$. For any $u, v in cal(H)$, the equality $chevron.l u, e^(i s H) Omega_plus.minus v chevron.r = chevron.l u, Omega_plus.minus e^(i s H_0) v chevron.r$ equates the Fourier--Stieltjes transforms of the complex Borel measures $B |-> chevron.l u, E_H(B) Omega_plus.minus v chevron.r$ and $B |-> chevron.l u, Omega_plus.minus E_(H_0)(B) v chevron.r$, whence $E_H(B) Omega_plus.minus = Omega_plus.minus E_(H_0)(B)$ for all Borel sets $B subset.eq RR$ and $f(H) Omega_plus.minus = Omega_plus.minus f(H_0)$ for all bounded Borel $f$. In particular, for $phi in cal(H)_"ac"(H_0)$,
  $ chevron.l Omega_plus.minus phi, E_H(B) Omega_plus.minus phi chevron.r = chevron.l Omega_plus.minus phi, Omega_plus.minus E_(H_0)(B) phi chevron.r = chevron.l phi, E_(H_0)(B) phi chevron.r, $
  which is absolutely continuous with respect to Lebesgue measure; hence $op("Ran")(Omega_plus.minus) subset.eq cal(H)_"ac"(H)$.

  *(3).* Let $cal(R) := op("Ran")(Omega_+) = op("Ran")(Omega_-)$. Since $Omega_plus.minus$ are partial isometries onto $cal(R)$, we have $Omega_+ Omega_+^* = P_(cal(R)) = Omega_- Omega_-^*$. On $cal(H)_"ac"(H_0)$,
  $ S^* S = Omega_-^* (Omega_+ Omega_+^*) Omega_- = Omega_-^* P_(cal(R)) Omega_- = Omega_-^* Omega_- = I_(cal(H)_"ac"(H_0)), $
  and symmetrically $S S^* = Omega_+^* (Omega_- Omega_-^*) Omega_+ = Omega_+^* Omega_+ = I_(cal(H)_"ac"(H_0))$, so $S$ is unitary on $cal(H)_"ac"(H_0)$. Taking adjoints in $e^(-i s H) Omega_+ = Omega_+ e^(-i s H_0)$ gives $Omega_+^* e^(i s H) = e^(i s H_0) Omega_+^*$, whence $e^(i s H_0) S = Omega_+^* e^(i s H) Omega_- = Omega_+^* Omega_- e^(i s H_0) = S e^(i s H_0)$.
]

Existence of the wave operators for short-range potentials follows from an elegant $L^1$-in-time integrability criterion due to Cook (1957), paired with nonstationary phase decay of free wave packets.

#theorem("Cook\u{2019}s criterion and existence for short-range potentials")[
  + *(Cook's criterion)* Let $H_0$ and $H$ be self-adjoint with $V := H - H_0$ defined on $D(H_0) inter D(H)$. Suppose $D subset.eq cal(H)_"ac"(H_0)$ is dense in $cal(H)_"ac"(H_0)$ and for every $phi in D$ there exists $T_0 > 0$ such that $e^(-i t H_0) phi in D(H_0) inter D(H)$ for $|t| >= T_0$, $t |-> V e^(-i t H_0) phi$ is continuous, and
    $ integral_(T_0)^infinity ||V e^(minus.plus i t H_0) phi|| dif t < infinity. $
    Then the M#("\u{00F8}")ller wave operators $Omega_plus.minus(H, H_0)$ exist.
  + *(Short-range potentials)* Let $H_0 = -Delta$ on $L^2(RR^d)$ ($d >= 1$) and $H = -Delta + V$, where $V : RR^d -> RR$ is measurable and satisfies the short-range decay bound $|V(x)| <= C (1 + |x|)^(-1 - epsilon)$ for some $C, epsilon > 0$. Then $Omega_plus.minus(H, H_0)$ exist.
] <p6-qms-thm-cook>

#proof[
  *(1).* Set $W(t) := e^(i t H) e^(-i t H_0)$. For $phi in D$ and $|t| >= T_0$, $t |-> W(t) phi$ is strongly $C^1$ with derivative $W'(t) phi = i e^(i t H) (H - H_0) e^(-i t H_0) phi = i e^(i t H) V e^(-i t H_0) phi$. Hence, for $t_2 > t_1 >= T_0$,
  $ ||W(t_2) phi - W(t_1) phi|| = ||integral_(t_1)^(t_2) i e^(i t H) V e^(-i t H_0) phi dif t|| <= integral_(t_1)^(t_2) ||V e^(-i t H_0) phi|| dif t -> 0 $
  as $t_1, t_2 -> +infinity$. Thus $lim_(t -> +infinity) W(t) phi$ exists for every $phi in D$. Since $||W(t)|| = 1$ for all $t$ and $D$ is dense in $cal(H)_"ac"(H_0)$, the uniform boundedness principle / $epsilon / 3$ argument yields existence of $Omega_+ phi$ for all $phi in cal(H)_"ac"(H_0)$ (and trivially $0$ on $cal(H)_"ac"(H_0)^perp$). The limit $t -> -infinity$ is identical.

  *(2).* Since $V$ is bounded, $D(H) = D(H_0) = H^2(RR^d)$. Adopt the unitary Fourier convention $hat(phi)(k) := (2 pi)^(-d / 2) integral_(RR^d) e^(-i k dot.c x) phi(x) dif x$, so $(e^(-i t H_0) phi)(x) = (2 pi)^(-d / 2) integral_(RR^d) e^(i (x dot.c k - t |k|^2)) hat(phi)(k) dif k$. Let $D$ be the set of $phi in cal(S)(RR^d)$ with $hat(phi) in C_c^infinity(RR^d without {0})$; since ${0}$ has measure zero, $D$ is dense in $L^2(RR^d)$ and invariant under $e^(-i t H_0)$.

  Fix $phi in D$, and choose $c > 0$ such that $|k| >= 2 c$ on $op("supp")(hat(phi))$. For $|t| >= 1$, split $RR^d$ into the outer region $|x| >= c |t|$ and the classically forbidden inner region $|x| < c |t|$. On $|x| >= c |t|$, the decay of $V$ and unitarity of $e^(-i t H_0)$ give
  $ ||1_(|x| >= c |t|) V e^(-i t H_0) phi||_2 <= C (1 + c |t|)^(-1 - epsilon) ||phi||_2, $
  which is integrable on $[1, infinity)$ because $epsilon > 0$. On $|x| < c |t|$ and $k in op("supp")(hat(phi))$, the phase $Phi(k) := x dot.c k - t |k|^2$ satisfies $|nabla_k Phi(k)| = |x - 2 t k| >= 2 |t| |k| - |x| >= 3 c |t|$. Integrating by parts $N$ times using the operator $L := (nabla_k Phi dot.c nabla_k) / (i |nabla_k Phi|^2)$ (as in the nonstationary phase lemma of #part-ref(<cha-noteC>, [Part VII, Extended Note on microlocal calculus]); every $k$-derivative of the coefficients of $L$ stays $O(|t|^(-1))$) gives $|(e^(-i t H_0) phi)(x)| <= C_N |t|^(-N)$ uniformly on $|x| < c |t|$. Choosing $N > d / 2 + 1$ yields
  $ ||1_(|x| < c |t|) V e^(-i t H_0) phi||_2 <= ||V||_infinity op("vol")(B_(c |t|))^(1 / 2) C_N |t|^(-N) = O(|t|^(d / 2 - N)), $
  which is also integrable on $[1, infinity)$. Thus $||V e^(-i t H_0) phi||_2 in L^1(RR without (-1, 1))$, and part (1) proves that $Omega_plus.minus$ exist.
]

#remark("Long-range Coulomb scattering and asymptotic completeness")[
  The exponent $-1 - epsilon$ in @p6-qms-thm-cook is sharp: for the attractive Coulomb potential $V(x) = -Z / |x|$, a free wave packet with velocity $2 k$ experiences $V(2 k t) tilde.op -Z / (2 |k| dot.c |t|)$, whose non-integrable tail produces a logarithmic phase shift, so ordinary M#("\u{00F8}")ller wave operators fail to exist and must be replaced by Dollard's modified wave operators $op("s-lim")_(t -> plus.minus infinity) e^(i t H) exp(-i t H_0 + i (Z / (2 H_0^(1 / 2))) op("sgn")(t) ln |t|)$. Proving *asymptotic completeness* $op("Ran")(Omega_plus.minus) = cal(H)_"ac"(H)$ (and $cal(H)_"sc"(H) = {0}$) for short-range potentials is substantially deeper than existence: stationary proofs (Agmon--Kuroda) rely on the limiting absorption principle for $R(lambda plus.minus i 0)$ between weighted spaces $L^2_s(RR^d) -> L^2_(-s)(RR^d)$ ($s > 1 / 2$), while Enss's time-dependent geometric proof and Mourre's positive-commutator estimate track outgoing/incoming phase-space propagation directly.
] <p6-qms-rem-asymptotic-completeness>

Stationary scattering expresses the $S$-matrix directly in terms of boundary values of the resolvent $R(z) := (H - z)^(-1)$ on the continuous spectrum $[0, infinity)$. On $RR^3$, for $z = lambda^2$ with $op("Im")(lambda) > 0$, the free resolvent $R_0(lambda^2) := (-Delta - lambda^2)^(-1)$ has the explicit integral kernel
$ R_0(lambda^2)(x, y) = (e^(i lambda |x - y|)) / (4 pi |x - y|), $
which obeys the outgoing Sommerfeld radiation condition as $op("Im")(lambda) -> 0^+$ for $lambda = k > 0$. Assuming $V in L^infinity(RR^3)$ has compact support (or rapid decay $O(|x|^(-3 - epsilon))$ so that $V in L^1 inter L^2$) and that $I + R_0(|k|^2 + i 0) V$ is invertible on the appropriate weighted space, the resolvent identity $R(z) = R_0(z) - R_0(z) V R(z)$ yields for each incoming plane wave $phi_k(x) = e^(i k dot.c x)$ ($k in RR^3 without {0}$) a distorted scattering solution $psi_k^(+)$ solving $(-Delta + V) psi_k^(+) = |k|^2 psi_k^(+)$ via the *Lippmann--Schwinger integral equation*:
$ psi_k^(+)(x) = e^(i k dot.c x) - 1 / (4 pi) integral_(RR^3) (e^(i |k| |x - y|)) / (|x - y|) V(y) psi_k^(+)(y) dif y, quad "i.e., " (I + R_0(|k|^2 + i 0) V) psi_k^(+) = phi_k. $
Expanding $|x - y| = |x| - (x / |x|) dot.c y + O(|x|^(-1))$ for $x = r omega$ ($omega in S^2$) yields the far-field asymptotics $psi_k^(+)(r omega) = e^(i k dot.c (r omega)) + (e^(i |k| r) / r) f(|k| omega, k) + o(r^(-1))$ with *scattering amplitude* $f(k', k) := -(4 pi)^(-1) integral_(RR^3) e^(-i k' dot.c y) V(y) psi_k^(+)(y) dif y$ (whose leading iteration $psi_k^(+) approx phi_k$ is the *first Born approximation* $f_"Born"(k', k) = -(4 pi)^(-1) integral e^(-i (k' - k) dot.c y) V(y) dif y$, converging absolutely because $V in L^1(RR^3)$).

Even more remarkably, in $d = 3$ the free resolvent kernel $e^(i lambda |x - y|) / (4 pi |x - y|)$ is entire in $lambda in CC$ once cut off in space (more generally, the cut-off free resolvent is entire in every odd dimension $d >= 3$, meromorphic with a simple pole at $lambda = 0$ in $d = 1$ via $i e^(i lambda |x - y|) / (2 lambda)$, and continues to the logarithmic cover of $CC without {0}$ in even dimensions), allowing the interacting resolvent to cross the continuous spectrum onto the *unphysical sheet* $op("Im")(lambda) < 0$.

#theorem("Meromorphic continuation of the resolvent and quantum resonances")[
  Let $V in L^infinity(RR^3)$ be real-valued with compact support, and let $H = -Delta + V$ on $L^2(RR^3)$. For any $chi in C_c^infinity(RR^3)$, the cut-off resolvent $lambda |-> chi (H - lambda^2)^(-1) chi in cal(B)(L^2(RR^3))$, defined and meromorphic on the physical half-plane $op("Im")(lambda) > 0$ (with poles only at $lambda = i kappa_j$, $kappa_j > 0$, corresponding to $L^2$-eigenvalues $E_j = -kappa_j^2 < 0$), extends to a meromorphic family of bounded operators on all of $CC$ with finite-rank poles.
] <p6-qms-thm-resonances>

#proof[
  Replacing $chi$ if necessary by a smooth compactly supported cutoff $tilde(chi)$ with $tilde(chi) = 1$ on $op("supp")(chi) union op("supp")(V)$ (so $tilde(chi) V = V$ and $chi = chi tilde(chi)$), it suffices to continue $tilde(chi) R(lambda^2) tilde(chi)$; write $chi$ for $tilde(chi)$. For $op("Im")(lambda) > 0$, the second resolvent identity $R(lambda^2)(I + V R_0(lambda^2)) = R_0(lambda^2)$ multiplied on the right by $chi$ and using $V = chi V$ gives
  $ R(lambda^2) chi (I + V R_0(lambda^2) chi) = R_0(lambda^2) chi, $
  and hence $chi R(lambda^2) chi = chi R_0(lambda^2) chi (I + K(lambda))^(-1)$, where $K(lambda) := V R_0(lambda^2) chi$.

  For *every* $lambda in CC$, the operator $K(lambda)$ has integral kernel $K(lambda; x, y) = V(x) e^(i lambda |x - y|) chi(y) / (4 pi |x - y|)$. Because $V$ and $chi$ have compact support and $|x - y|^(-2)$ is locally integrable in $RR^3$,
  $ integral_(RR^3) integral_(RR^3) |K(lambda; x, y)|^2 dif x dif y <= (||V||_infinity^2 ||chi||_infinity^2) / (16 pi^2) e^(2 |op("Im")(lambda)| D) integral_(op("supp")(V)) integral_(op("supp")(chi)) (dif x dif y) / (|x - y|^2) < infinity, $
  where $D := op("diam")(op("supp")(V) union op("supp")(chi))$. Thus $lambda |-> K(lambda)$ is an entire holomorphic family of Hilbert--Schmidt (hence compact) operators on $L^2(RR^3)$, and likewise $lambda |-> chi R_0(lambda^2) chi$ is entire in $cal(B)(L^2(RR^3))$.

  For $lambda = i kappa$ with $kappa > 0$, self-adjointness of $-Delta >= 0$ gives $||R_0(-kappa^2)|| = kappa^(-2)$, so $||K(i kappa)|| <= ||V||_infinity ||chi||_infinity kappa^(-2) < 1$ for sufficiently large $kappa$. Hence $I + K(i kappa)$ is invertible. By the *analytic Fredholm theorem*, $(I + K(lambda))^(-1)$ extends meromorphically from ${ op("Im")(lambda) > 0 }$ to all of $CC$ with finite-rank residues at its poles. Consequently $chi R(lambda^2) chi = chi R_0(lambda^2) chi (I + K(lambda))^(-1)$ is meromorphic on $CC$ with finite-rank poles. On $op("Im")(lambda) > 0$, self-adjointness of $H$ restricts poles of $R(lambda^2)$ to the positive imaginary axis $lambda = i kappa_j$, and because $V R_0(-1)$ is compact (Hilbert--Schmidt), @p6-qms-thm-weyl-minmax(1) gives $sigma_"ess"(H) = [0, infinity)$, so every $E_j = -kappa_j^2 < 0$ is an isolated negative eigenvalue of finite multiplicity.
]

#remark("Quantum resonances and Part VII microlocal analysis")[
  The poles $lambda_j = omega_j - i Gamma_j / 2$ ($Gamma_j > 0$) of $chi R(lambda^2) chi$ in the lower half-plane $op("Im")(lambda) < 0$ are *quantum resonances* (scattering poles). When $omega_j > 0$, $lambda_j^2 = (omega_j^2 - Gamma_j^2 / 4) - i omega_j Gamma_j$, so resonant states decay in amplitude like $|e^(-i lambda_j^2 t)| = e^(-omega_j Gamma_j t)$ (energy width $-2 op("Im")(lambda_j^2) = 2 omega_j Gamma_j$); an isolated resonance close to the real axis ($0 < Gamma_j << omega_j$) produces a sharp Lorentzian (Breit--Wigner) peak of energy width $2 omega_j Gamma_j$ in the scattering cross-section. In the semiclassical regime $H_h = -h^2 Delta + V$ with $V in C_c^infinity(RR^3)$, the distribution of resonances near the real axis is governed by the microlocal analysis of #part-ref(<cha-noteC>, [Part VII, Extended Note on microlocal calculus]) and the classical Hamiltonian flow (#part-ref(<de-dynamics>, [Part VIII, Ch. 2])) of the principal symbol $p(x, xi) = |xi|^2 + V(x)$: a positive energy window uniformly non-trapping for the classical flow admits a logarithmic resonance-free strip $op("Im")(lambda) >= -C h ln(1 / h)$, whereas shape resonances in potential wells separated by barriers generate exponentially small widths $O(e^(-c / h))$ via quantum tunneling (while unstable hyperbolic trapping, such as a nondegenerate barrier top, typically yields widths of order $O(h)$).
] <p6-qms-rem-microlocal-resonances>

#reference-note[
  Self-adjoint extensions, Kato--Rellich, Weyl's theorem, min--max, and Stone--von Neumann follow Reed--Simon, *Methods of Modern Mathematical Physics*, Vols. I--IV, and Hall, *Quantum Theory for Mathematicians*; the Trotter--Kato and Feynman--Kac theory follows Simon, *Functional Integration and Quantum Physics*, and Cameron (1960), "A family of integrals serving to connect the Wiener and Feynman integrals," *Journal of Mathematics and Physics* 39, 126--140; mathematical scattering theory and resonances follow Yafaev, *Mathematical Scattering Theory*, and Dyatlov--Zworski, *Mathematical Theory of Scattering Resonances*.
] <p6-qms-ref>

== Exercises <p6-qms-sec-exercises>

#exercise("Deficiency indices and self-adjoint extensions on the half-line")[
  Consider the symmetric operator $T = -dif^2 / (dif x^2)$ on $D(T) = C_c^infinity(0, infinity) subset.eq L^2(0, infinity)$, with closure $overline(T)$ on $H_0^2(0, infinity)$. Show that the deficiency subspaces $ker(T^* minus.plus i)$ are spanned by $e^((-1 + i) x / sqrt(2))$ and $e^((-1 - i) x / sqrt(2))$ respectively, so $n_+(T) = n_-(T) = 1$. Apply @p6-qms-thm-von-neumann to $overline(T)$ to parametrize all self-adjoint extensions by a circle parameter $theta in [0, pi)$ corresponding to the Robin boundary conditions $u'(0) = tan(theta) u(0)$ (with $theta = pi / 2$ giving the Dirichlet Friedrichs extension $u(0) = 0$), and show that extensions with $tan(theta) < 0$ possess a single negative bound state.
] <p6-qms-exer-half-line>

#exercise("Kato\u{2013}Rellich for " + $L^2(RR^3) + L^infinity(RR^3)$ + " potentials")[
  Using the Sobolev embedding $||u||_infinity <= C (epsilon ||-Delta u||_2 + epsilon^(-3) ||u||_2)$ for $u in H^2(RR^3)$ (deduced via Plancherel and Cauchy--Schwarz on $(1 + 4 pi^2 |xi|^2)^(-1) in L^2(RR^3)$), prove that every real potential $V = V_2 + V_infinity in L^2(RR^3) + L^infinity(RR^3)$ is $(-Delta)$-bounded with relative bound $0$, and hence $H = -Delta + V$ is self-adjoint on $H^2(RR^3)$. Verify that the multi-electron atomic potential $sum_(j = 1)^N (-Z / |x_j|) + sum_(j < k) (1 / |x_j - x_k|)$ satisfies Kato--Rellich on $L^2(RR^(3 N))$.
] <p6-qms-exer-kato-l2>

#exercise("Mehler\u{2019}s formula via the Feynman\u{2013}Kac integral")[
  For the one-dimensional harmonic oscillator $H = -(1 / 2) dif^2 / (dif x^2) + (1 / 2) omega^2 x^2$ with $omega > 0$, extend @p6-qms-thm-feynman-kac to the unbounded potential $V(x) = (1 / 2) omega^2 x^2$ via bounded truncations $V_m = min(V, m)$ (using monotone form convergence and dominated convergence on paths, or Kato's form-sum splitting @p6-qms-thm-trotter-kato(2)) to verify that the heat kernel $(e^(-t H))(x, y)$ is given by *Mehler's formula*:
  $ (e^(-t H))(x, y) = (omega / (2 pi sinh(omega t)))^(1 / 2) exp(-(omega / (2 sinh(omega t))) ((x^2 + y^2) cosh(omega t) - 2 x y)). $
  Deduce by expanding in powers of $e^(-omega t)$ as $t -> infinity$ that the eigenvalues of $H$ are $E_n = omega (n + 1 / 2)$ ($n = 0, 1, 2, ...$).
] <p6-qms-exer-mehler>

#exercise("Exact resonances of a one-dimensional square well")[
  Consider $H = -dif^2 / (dif x^2) + V_0 dot.c 1_([-a, a])(x)$ on $L^2(RR)$ with $V_0 in RR$ and $a > 0$. Match outgoing solutions $c_+ e^(i lambda x)$ for $x > a$ and $c_- e^(-i lambda x)$ for $x < -a$ with even ($c_+ = c_-$) and odd ($c_+ = -c_-$) solutions inside $[-a, a]$ (wave number $mu = (lambda^2 - V_0)^(1 / 2)$) to obtain the entire resonance equations $i lambda cos(mu a) + mu sin(mu a) = 0$ (even, i.e., $i lambda = -mu tan(mu a)$) and $i lambda (sin(mu a) / mu) - cos(mu a) = 0$ (odd, i.e., $i lambda = mu cot(mu a)$ for $mu != 0$). Verify that for $V_0 > 0$ (a potential barrier) there are no poles in $op("Im")(lambda) >= 0$, while infinitely many resonances lie in the lower half-plane $op("Im")(lambda) < 0$.
] <p6-qms-exer-square-well>

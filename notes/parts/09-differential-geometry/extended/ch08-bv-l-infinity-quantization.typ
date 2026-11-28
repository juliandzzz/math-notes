#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note

= BV Formalism, L-Infinity Algebras, and Deformation and Geometric Quantization <p9-note-bv-quantization>

Classical mechanics and field theory live on symplectic manifolds (#part-ref(<dg-extC-sec-symplectic>, [Part IX, Extended Note 3])) with observables governed by Poisson brackets (#part-ref(<dg-extE-sec-hamiltonian>, [Part IX, Extended Note 5])). Passing from a classical system to a quantum theory---especially in the presence of gauge symmetries, degenerate critical loci, or non-symplectic Poisson brackets---requires four intertwined geometric and homological frameworks: the *Batalin--Vilkovisky (BV) formalism* on odd symplectic manifolds, *homotopy algebras* ($L_infinity$ and $A_infinity$ structures) controlling classical equations of motion and perturbative Feynman expansions, *deformation quantization* via the Moyal star product and Kontsevich formality, and *Kostant--Souriau geometric quantization* culminating in the *Kirillov orbit method*.

== Odd Symplectic Geometry and the Batalin--Vilkovisky Formalism <p9-bvq-sec-bv>

In #part-ref(<p11-qr-sec-berezin-brst>, [Part XI, Extended Note 5]), anticommuting ghost fields and the BRST differential recast gauge fixing as cochain cohomology (#part-ref(<co4-unit-homalg>, [Part V, Chapter 5])). When gauge symmetries close only on-shell, or when symmetries are reducible (ghosts-for-ghosts), the BRST complex is replaced by the *Batalin--Vilkovisky (BV) formalism*, which places fields and equations of motion on equal footing inside a $(-1)$-shifted cotangent bundle.

Let $V = plus.o.big_(k in ZZ) V^k$ be a $ZZ$-graded vector space over $RR$ (or $CC$), with *degree shift* $V[n]$ defined by $(V[n])^k := V^(k + n)$. A finite-dimensional *$ZZ$-graded manifold* $cal(M) = (M_0, cal(O)_(cal(M)))$ is a locally ringed space modeled on $(U, C^infinity(U) times.o hat(op("Sym"))(W^*))$ for a finite-dimensional graded space $W = plus.o.big_(k != 0) W^k$, where multiplication is graded-commutative: $x y = (-1)^(|x| |y|) y x$ for homogeneous elements of degrees $|x|, |y| in ZZ$ (called *ghost number*). Given a graded manifold of fields $cal(F)$ with local coordinates $phi^a$ ($a = 1, dots, N$), its *$(-1)$-shifted cotangent bundle* $T^*[-1] cal(F)$ carries canonical Darboux coordinates $(phi^a, phi_a^+)$ where the conjugate *antifield* $phi_a^+$ has opposite parity and degree
$
  |phi_a^+| = -1 - |phi^a|, quad "so that" quad |phi^a| + |phi_a^+| = -1.
$
The canonical *odd symplectic form* of degree $-1$ is $omega := sum_(a = 1)^N dif phi_a^+ and dif phi^a$. Recall that left and right partial derivatives of a homogeneous function $F in cal(A) := cal(O)(T^*[-1] cal(F))$ with respect to a coordinate $x$ are related by $partial_R F / partial x = (-1)^(|x|(|F| + 1)) partial_L F / partial x$.

#definition("BV antibracket and odd BV Laplacian")[
  On $cal(A) = cal(O)(T^*[-1] cal(F))$ in canonical Darboux coordinates $(phi^a, phi_a^+)$, the *BV antibracket* $(dot.c, dot.c) : cal(A) times.o cal(A) -> cal(A)$ of degree $+1$ (i.e., $|(F, G)| = |F| + |G| + 1$) is globally coordinate-invariant and given locally by
  $
    (F, G) &:= sum_(a = 1)^N ( (partial_R F) / (partial phi^a) (partial_L G) / (partial phi_a^+) - (partial_R F) / (partial phi_a^+) (partial_L G) / (partial phi^a) ).
  $
  Choosing a nowhere-vanishing Berezinian density $rho$ on $cal(F)$ induces a compatible Berezinian volume form $mu = rho^(times.o 2)$ on $T^*[-1] cal(F)$ (locally $mu = product_a dif phi^a dif phi_a^+$ in volume-preserving Darboux charts; note that a general base change $x' = f(x)$, $x'^+ = x^+ / f'(x)$ scales the flat Darboux Berezinian by $op("Ber")(x', x'^+) = (f'(x))^2$). Relative to $mu$, the globally well-defined *odd BV Laplacian* $Delta = Delta_mu : cal(A) -> cal(A)$ of degree $+1$ takes the local Darboux form
  $
    Delta F := sum_(a = 1)^N (-1)^(|phi^a|) (partial_L) / (partial phi^a) (partial_L F) / (partial phi_a^+).
  $
  (Intrinsically, $Delta$ acts canonically on half-densities $op("Dens")^(1 / 2)(T^*[-1] cal(F))$ without choosing $mu$, and $Delta_mu F := mu^(-1 / 2) Delta(F mu^(1 / 2))$.)
] <p9-bvq-def-bv-antibracket>

#theorem("BV algebra identities and Gerstenhaber structure")[
  For all homogeneous $F, G, H in cal(A) = cal(O)(T^*[-1] cal(F))$, the operators $(dot.c, dot.c)$ and $Delta$ satisfy:
  + *Nilpotency of $Delta$:* $Delta^2 = 0$.
  + *Failure of the Leibniz rule:* $Delta(F G) = (Delta F) G + (-1)^(|F|) F (Delta G) + (-1)^(|F|) (F, G)$.
  + *Graded antisymmetry:* $(F, G) = -(-1)^((|F| + 1)(|G| + 1)) (G, F)$.
  + *Graded Leibniz rule:* $(F, G H) = (F, G) H + (-1)^((|F| + 1) |G|) G (F, H)$.
  + *Derivation compatibility:* $Delta(F, G) = (Delta F, G) + (-1)^(|F| + 1) (F, Delta G)$.
  + *Graded Jacobi identity:* $(F, (G, H)) = ((F, G), H) + (-1)^((|F| + 1)(|G| + 1)) (G, (F, H))$, equivalently $(-1)^((|F|+1)(|H|+1)) (F, (G, H)) + "cyclic" = 0$.
] <p9-bvq-thm-bv-algebra>

#proof[
  Write $p_a := |phi^a|$, $q_a := |phi_a^+| = -1 - p_a$, so $p_a + q_a equiv 1 mod 2$ and $p_a q_a equiv 0 mod 2$.

  *(1)* Set $D_a := (-1)^(p_a) partial_(phi^a) partial_(phi_a^+)$ (using left derivatives). Since left partial derivatives graded-commute ($partial_x partial_y = (-1)^(|x||y|) partial_y partial_x$), moving the pair $(partial_(phi^a), partial_(phi_a^+))$ past $(partial_(phi^b), partial_(phi_b^+))$ multiplies by $(-1)^((p_a + q_a)(p_b + q_b)) = (-1)^1 = -1$. Thus $D_a D_b = -D_b D_a$ for all $a, b$ (for $a = b$, one of $phi^a, phi_a^+$ is odd so its square derivative vanishes), whence $Delta^2 = frac(1, 2) sum_(a, b) (D_a D_b + D_b D_a) = 0$.

  *(2)* Applying $partial_(phi^a) partial_(phi_a^+)$ to $F G$ via the graded left Leibniz rule and multiplying by $(-1)^(p_a)$ yields
  $
    D_a(F G) &= (D_a F) G + (-1)^(|F|) F (D_a G) + (-1)^(p_a + q_a |F|) (partial_(phi^a) F)(partial_(phi_a^+) G) \
    &quad + (-1)^(p_a + p_a(|F| - q_a)) (partial_(phi_a^+) F)(partial_(phi^a) G).
  $
  Using $p_a + q_a |F| equiv p_a(|F| + 1) + |F| mod 2$ and $p_a + p_a(|F| - q_a) equiv q_a(|F| + 1) + |F| + 1 mod 2$, converting the first factor of the two cross terms to right derivatives produces $(-1)^(|F|) ((partial_R F / partial phi^a)(partial_L G / partial phi_a^+) - (partial_R F / partial phi_a^+)(partial_L G / partial phi^a))$. Summing over $a$ gives (2).

  *(3) and (4)* Graded-commutativity of $F G = (-1)^(|F||G|) G F$ applied to (2) immediately implies
  $
    (-1)^(|F|) (F, G) = (-1)^(|F||G| + |G|) (G, F),
  $
  and multiplying by $(-1)^(|F|)$ gives $(F, G) = -(-1)^((|F|+1)(|G|+1)) (G, F)$. For (4), expand $partial_L(G H) / partial phi_a^+ = (partial_L G / partial phi_a^+) H + (-1)^(q_a |G|) G (partial_L H / partial phi_a^+)$; moving $partial_R F / partial phi^a$ of degree $|F| - p_a$ past $G$ contributes $(-1)^((q_a + |F| - p_a)|G|) = (-1)^((|F|+1)|G|)$, and the second term of $(F, G H)$ gives the identical sign $(-1)^((p_a + |F| - q_a)|G|) = (-1)^((|F|+1)|G|)$.

  *(5)* Apply $Delta$ to (2) and use $Delta^2 = 0$: expanding $Delta((Delta F) G)$ and $(-1)^(|F|) Delta(F (Delta G))$ via (2), the two $(Delta F)(Delta G)$ terms carry opposite signs $(-1)^(|F|+1)$ and $(-1)^(|F|)$ and cancel, leaving $0 = (-1)^(|F|+1) (Delta F, G) + (F, Delta G) + (-1)^(|F|) Delta(F, G)$, which rearranges to (5).

  *(6)* Compute $Delta(F, G H)$ in two ways. On the one hand, applying (5), (2), and (4) yields
  $
    Delta(F, G H) &= (Delta F, G) H + (-1)^(|F||G|) G (Delta F, H) + (-1)^(|F|+1) (F, Delta G) H + (-1)^((|F|+1)|G|) (Delta G)(F, H) \
    &quad + (-1)^(|F|+|G|+1) (F, G)(Delta H) + (-1)^(|F||G|+|F|+1) G (F, Delta H) + (-1)^(|F|+|G|+1) (F, (G, H)).
  $
  On the other hand, applying $Delta$ to the right-hand side of (4) via (2) and (5) produces the exact same six lower-order terms plus $(-1)^(|F|+|G|+1) ((F, G), H) + (-1)^(|F||G|) (G, (F, H))$. Subtracting the two expansions and multiplying by $(-1)^(|F|+|G|+1)$ proves (6).
]

Notice from item (3) of @p9-bvq-thm-bv-algebra that for an *even* function $S in cal(A)^0$ (ghost number $0$), $(S, S)$ is symmetric rather than identically zero, whereas the graded Jacobi identity gives $(S, (S, F)) = frac(1, 2) ((S, S), F)$ for every $F in cal(A)$.

#definition("Classical and Quantum Master Equations")[
  An even action functional $S in cal(A)^0$ satisfies:
  + the *Classical Master Equation (CME)* if $(S, S) = 0$;
  + the *Quantum Master Equation (QME)* (in units $planck = 1$) if $Delta S + frac(1, 2)(S, S) = 0$ (or $planck Delta S + frac(1, 2)(S, S) = 0$ with $planck$ explicit).
  Whenever $S$ solves the CME, the operator $s_S := (S, dot.c) : cal(A)^k -> cal(A)^(k + 1)$ is a graded derivation satisfying $s_S^2 = 0$, called the *BV--BRST differential*, and $H^bullet(cal(A), s_S)$ is the *BV--BRST cohomology*.
] <p9-bvq-def-master-eq>

#proposition("Exponential QME identity and BV\u{2013}BRST reduction")[
  + For any $S in cal(A)^0$, $Delta(e^S) = (Delta S + frac(1, 2)(S, S)) e^S$. Hence, for a nonzero scalar parameter $planck > 0$, $S$ satisfies $planck Delta S + frac(1, 2)(S, S) = 0$ if and only if $Delta(e^(S / planck)) = 0$ (when $planck$ is a formal parameter and $S$ has nonzero classical body, $e^(S / planck)$ is interpreted as a formal WKB symbol via $e^(-S / planck) Delta(e^(S / planck)) = planck^(-2)(planck Delta S + frac(1, 2)(S, S))$).
  + Let a Lie algebra $frak(g)$ with basis ${T_A}$ and structure constants $[T_A, T_B] = f_(A B)^C T_C$ act smoothly on a classical field manifold $M$ via a Lie algebra *homomorphism* $rho : frak(g) -> frak(X)(M)$, $T_A |-> rho_A = rho_A^i(phi) partial_(phi^i)$ (so $[rho_A, rho_B] = f_(A B)^C rho_C$, as for a right $G$-action or negated left fundamental vector fields), leaving $S_0 in C^infinity(M)$ invariant ($rho_A(S_0) = 0$). On $T^*[-1](M times frak(g)[1])$ with fields $phi^i$ (deg $0$), ghosts $c^A$ (deg $+1$), and antifields $phi_i^+$ (deg $-1$), $c_A^+$ (deg $-2$), the minimal BV action
    $
      S_("BV") := S_0(phi) + sum_(i, A) phi_i^+ rho_A^i(phi) c^A + frac(1, 2) sum_(A, B, C) c_C^+ f_(A B)^C c^A c^B
    $
    satisfies the Classical Master Equation $(S_("BV"), S_("BV")) = 0$. Its differential $s_(S_("BV")) = (S_("BV"), dot.c)$ acts on coordinates by
    $
      s_(S_("BV")) phi^i = sum_A rho_A^i c^A, quad s_(S_("BV")) c^C = -frac(1, 2) sum_(A, B) f_(A B)^C c^A c^B, \
      s_(S_("BV")) phi_i^+ = (partial S_0) / (partial phi^i) + sum_(j, A) phi_j^+ (partial rho_A^j) / (partial phi^i) c^A,
    $
    combining the *Koszul--Tate differential* of $dif S_0$ (which forms an acyclic resolution of $cal(O)(op("Crit")(S_0))$ under regularity of $dif S_0$ and freeness of the gauge action, and otherwise requires higher antifields/ghosts-for-ghosts) with the *Chevalley--Eilenberg differential* of the $frak(g)$-action.
] <p9-bvq-prop-bv-brst>

#proof[
  *(1)* We show by induction on $n >= 0$ that $Delta(S^n) = n S^(n - 1) Delta S + binom(n, 2) S^(n - 2) (S, S)$. The cases $n = 0, 1$ are immediate. Since $|S| = 0$, @p9-bvq-thm-bv-algebra(2) and (4) give $(S, S^n) = n S^(n - 1)(S, S)$ and
  $
    Delta(S^(n + 1)) &= (Delta S) S^n + S Delta(S^n) + (S, S^n) \
    &= (n + 1) S^n Delta S + (binom(n, 2) + n) S^(n - 1)(S, S),
  $
  completing the induction. Dividing by $n!$ and summing over $n >= 0$ gives $Delta(e^S) = (Delta S + frac(1, 2)(S, S)) e^S$.

  *(2)* Write $S_("BV") = S_0 + S_1 + S_2$ according to antifield type. Since $S_0$ has no antifields, $(S_0, S_0) = 0$ and $(S_0, S_2) = 0$. Grouping $(S_("BV"), S_("BV"))$ by antifield degree:
  - Antifield degree $0$: $2 (S_0, S_1) = 2 sum_(i, A) (partial S_0 / partial phi^i) rho_A^i c^A = 2 sum_A rho_A(S_0) c^A = 0$ by $frak(g)$-invariance of $S_0$.
  - Linear in $phi^+$: $(S_1, S_1) + 2(S_1, S_2)$. Using $partial_R S_1 / partial phi_j^+ = -rho_A^j c^A$ and moving $phi_i^+$ (deg $-1$) past $c^A$ (deg $+1$), we compute $(S_1, S_1) = sum_(i, j, A, B) phi_i^+ (rho_B^j partial_j rho_A^i - rho_A^j partial_j rho_B^i) c^A c^B = -sum_(i, A, B) phi_i^+ [rho_A, rho_B]^i c^A c^B$. Meanwhile, contracting $c^C$ in $S_1$ with $c_C^+$ in $S_2$ yields $2(S_1, S_2) = sum_(i, A, B, C) phi_i^+ rho_C^i f_(A B)^C c^A c^B$. Their sum vanishes precisely because $[rho_A, rho_B] = f_(A B)^C rho_C$.
  - Linear in $c^+$: $(S_2, S_2) = sum_(A, B, C, D, E) c_C^+ f_(A D)^C f_(B E)^D c^A c^B c^E$, which vanishes by the antisymmetry of $c^A c^B c^E$ and the Jacobi identity for $f_(A B)^C$.
]

For a real scalar parameter $planck > 0$, quantizing a BV theory means integrating the half-density $e^(S / planck) mu^(1 / 2)$ over a half-dimensional *Lagrangian submanifold* $cal(L) subset.eq T^*[-1] cal(F)$ (satisfying $omega|_(cal(L)) = 0$ and maximal dimension: if $T^*[-1] cal(F)$ has superdimension $(m | m)$, then $cal(L)$ has superdimension $(m_0 | m_1)$ with $m_0 + m_1 = m$). Physically, choosing $cal(L)$ is *gauge fixing*: an odd *gauge-fixing fermion* $Psi in cal(O)(cal(F))^(-1)$ defines the graph Lagrangian $cal(L)_Psi := { phi_a^+ = partial_R Psi / partial phi^a }$.

#theorem("Schwarz BV\u{2013}Stokes theorem and gauge-fixing independence")[
  Equip $T^*[-1] cal(F)$ with a compatible Berezinian volume density $mu$ as in @p9-bvq-def-bv-antibracket (#part-ref(<p11-qr-def-berezin>, [Part XI, Extended Note 5])) and each boundaryless Lagrangian submanifold $cal(L) subset.eq T^*[-1] cal(F)$ with the induced half-density $mu^(1 / 2)|_(cal(L))$. For any $F in cal(A)$ whose support intersects the body of $cal(L)$ compactly (or decays rapidly with its derivatives along even directions on $cal(L)$):
  + $integral_(cal(L)) (Delta_mu F) mu^(1 / 2) = 0$.
  + If $Delta_mu F = 0$ (in particular $F = e^S$ with $S$ solving the QME at $planck = 1$), then the BV integral $Z(cal(L)) := integral_(cal(L)) F mu^(1 / 2)$ is invariant under smooth compactly supported Hamiltonian deformations of $cal(L)$.
] <p9-bvq-thm-bv-stokes>

#proof[
  *(1)* Covering $cal(L)$ by $mu$-compatible Darboux charts (in which $mu = product_a dif phi^a dif phi_a^+$ and $cal(L)$ is locally the zero section $cal(L)_0 = { phi_a^+ = 0 }$ with $mu^(1 / 2)|_(cal(L)_0) = product_a dif phi^a$) and using a smooth partition of unity on the body of $cal(L)$ reduces the integral to $cal(L)_0$. Each summand $(-1)^(|phi^a|) (partial_L / partial phi^a)(partial_L F / partial phi_a^+)$ is a total derivative in $phi^a$: for even $phi^a$ its integral vanishes by the fundamental theorem of calculus and compact support/rapid decay; for odd $phi^a$, $partial_L g / partial phi^a$ is independent of $phi^a$, so its Berezin integral $integral dif phi^a (partial_L g / partial phi^a)$ vanishes identically.

  *(2)* An infinitesimal deformation of $cal(L)$ is generated by an even Hamiltonian vector field $X_epsilon := (epsilon, dot.c)$ with odd Hamiltonian $epsilon in cal(A)^(-1)$ (e.g., $epsilon = delta Psi$ for a gauge-fixing fermion). Computing the Berezinian super-divergence of $X_epsilon = sum_a ((partial_L epsilon / partial phi^a) partial_(phi_a^+) - (partial_L epsilon / partial phi_a^+) partial_(phi^a))$ gives
  $
    op("div")_mu(X_epsilon) &= sum_a ((-1)^(|phi_a^+|) partial_(phi_a^+) partial_(phi^a) epsilon - (-1)^(|phi^a|) partial_(phi^a) partial_(phi_a^+) epsilon) = -2 Delta epsilon,
  $
  so $cal(L)_(X_epsilon)(mu^(1 / 2)) = frac(1, 2) op("div")_mu(X_epsilon) mu^(1 / 2) = -(Delta epsilon) mu^(1 / 2)$. Therefore, by @p9-bvq-thm-bv-algebra(2) with $|epsilon| = -1$,
  $
    delta integral_(cal(L)) F mu^(1 / 2) &= integral_(cal(L)) ((epsilon, F) - (Delta epsilon) F) mu^(1 / 2) \
    &= -integral_(cal(L)) (Delta(epsilon F) + epsilon Delta F) mu^(1 / 2) = 0,
  $
  where the first term vanishes by (1) and the second vanishes because $Delta F = 0$.
]

#remark("Infinite-dimensional BV quantization and renormalization")[
  In continuum quantum field theory, $Delta$ contracts fields and antifields at the same spacetime point and is therefore ill-defined without regularization. Costello and Gwilliam resolve this by splitting the action into a free part (defining a free differential $Q$) and a scale-$L$ effective interaction $I[L]$, introducing a heat-kernel regularized Laplacian $Delta_L$ and bracket $(dot.c, dot.c)_L$, and proving that the renormalized QME $Q I[L] + planck Delta_L I[L] + frac(1, 2)(I[L], I[L])_L = 0$ is compatible with the Wilsonian renormalization group flow (#part-ref(<p11-note-qft-rg-super>, [Part XI, Extended Note 5])).
] <p9-bvq-rem-renorm>

== Homotopy Algebras: L-Infinity and A-Infinity Algebras <p9-bvq-sec-homotopy>

Whenever a differential graded Lie or associative algebra is transferred onto its cohomology---whose induced binary product or bracket is strict, yet requires higher Massey operations to preserve the full homotopy type---or whenever a classical BV action contains quartic and higher interaction vertices (encoding $k$-ary brackets $ell_k$ with $k >= 3$, while cubic vertices encode binary brackets), strict Jacobi or associativity identities are replaced by *coherent higher homotopies*. The resulting structures are $L_infinity$ and $A_infinity$ algebras.

Let $V = plus.o.big_(k in ZZ) V^k$ be a $ZZ$-graded vector space over $KK in {RR, CC}$, and denote its shifted space by $V[1]$ with suspension isomorphism $s : V -> V[1]$ of degree $-1$, so that a homogeneous element $v = s x in V[1]$ carries shifted degree $|v|_(V[1]) := |x| - 1$. Consider two cofree conilpotent graded coalgebras:
- the *reduced tensor coalgebra* $overline(T)^c(V[1]) := plus.o.big_(n >= 1) (V[1])^(times.o n)$ with deconcatenation coproduct $overline(Delta)(v_1 times.o dots times.o v_n) = sum_(p = 1)^(n - 1) (v_1 times.o dots times.o v_p) times.o (v_(p + 1) times.o dots times.o v_n)$;
- the *reduced symmetric coalgebra* $overline(S)^c(V[1]) := plus.o.big_(n >= 1) op("Sym")^n(V[1])$ with unshuffle coproduct
  $
    overline(Delta)(v_1 dot.o dots dot.o v_n) &= sum_(p = 1)^(n - 1) sum_(sigma in op("Sh")(p, n - p)) epsilon(sigma; v) \
    &quad dot.c (v_(sigma(1)) dot.o dots dot.o v_(sigma(p))) times.o (v_(sigma(p + 1)) dot.o dots dot.o v_(sigma(n))),
  $
  where $op("Sh")(p, n - p)$ is the set of $(p, n - p)$-unshuffles ($sigma(1) < dots < sigma(p)$ and $sigma(p + 1) < dots < sigma(n)$) and $epsilon(sigma; v) in {plus.minus 1}$ is the Koszul sign of permuting $(v_1, dots, v_n)$ in $op("Sym")(V[1])$ (using the shifted degrees $|v_i|_(V[1])$).

By the universal property of cofree conilpotent coalgebras, a degree-$+1$ coderivation $D$ on $overline(T)^c(V[1])$ (resp. $overline(S)^c(V[1])$) is uniquely determined by its projection $pi_1 compose D$ onto cogenerators $V[1]$, i.e., a sequence of degree-$+1$ multilinear maps $b_k : (V[1])^(times.o k) -> V[1]$ (resp. graded-symmetric $b_k : op("Sym")^k(V[1]) -> V[1]$) for $k >= 1$. Explicitly, $D = sum_(k >= 1) hat(b)_k$, where
$
  hat(b)_k(v_1 times.o dots times.o v_n) &= sum_(r = 0)^(n - k) (-1)^(|v_1|_(V[1]) + dots + |v_r|_(V[1])) \
  &quad dot.c v_1 times.o dots times.o b_k(v_(r + 1), dots, v_(r + k)) times.o dots times.o v_n
$
on $overline(T)^c(V[1])$, and
$
  hat(b)_k(v_1 dot.o dots dot.o v_n) &= sum_(sigma in op("Sh")(k, n - k)) epsilon(sigma; v) \
  &quad dot.c b_k(v_(sigma(1)), dots, v_(sigma(k))) dot.o v_(sigma(k + 1)) dot.o dots dot.o v_(sigma(n))
$
on $overline(S)^c(V[1])$.

#definition("A-infinity and L-infinity algebras via coderivations")[
  + An *$A_infinity$-algebra* (strongly homotopy associative algebra) on $V$ is a degree-$+1$ coderivation $D$ on $overline(T)^c(V[1])$ satisfying $D^2 = 0$.
  + An *$L_infinity$-algebra* (strongly homotopy Lie algebra) on $V$ is a degree-$+1$ coderivation $D$ on $overline(S)^c(V[1])$ satisfying $D^2 = 0$.
  + An *$A_infinity$-morphism* (resp. *$L_infinity$-morphism*) $F : V arrow.r.squiggly W$ is a degree-$0$ morphism of dg coalgebras $F : (overline(T)^c(V[1]), D_V) -> (overline(T)^c(W[1]), D_W)$ (resp. on $overline(S)^c$) satisfying $D_W compose F = F compose D_V$; it is a *quasi-isomorphism* if its linear component $f_1 = pi_1 compose F|_(V[1]) : (V[1], b_1^V) -> (W[1], b_1^W)$ (equivalently $s_W^(-1) compose f_1 compose s_V : (V, ell_1^V) -> (W, ell_1^W)$) induces an isomorphism on cohomology.
] <p9-bvq-def-linf-ainf>

#proposition("Stasheff identities, higher Jacobi identities, and d\u{00E9}calage")[
  + The coderivation equation $D^2 = 0$ on $overline(T)^c(V[1])$ is equivalent to the *Stasheff identities*: for every $n >= 1$ and homogeneous $v_1, dots, v_n in V[1]$,
    $
      sum_(r + q + t = n, q >= 1) (-1)^(|v_1|_(V[1]) + dots + |v_r|_(V[1])) b_(r + 1 + t)(v_1, dots, v_r, b_q(v_(r + 1), dots, v_(r + q)), v_(r + q + 1), dots, v_n) = 0.
    $
  + The coderivation equation $D^2 = 0$ on $overline(S)^c(V[1])$ is equivalent to the *higher Jacobi identities*: for every $n >= 1$,
    $
      sum_(p + q = n + 1, p, q >= 1) sum_(sigma in op("Sh")(q, n - q)) epsilon(sigma; v) b_p(b_q(v_(sigma(1)), dots, v_(sigma(q))), v_(sigma(q + 1)), dots, v_(sigma(n))) = 0.
    $
  + Under the *d#("\u{00E9}")calage isomorphism*, define unshifted graded-antisymmetric brackets $ell_k : Lambda^k V -> V$ of degree $2 - k$ by
    $
      b_k(s x_1, dots, s x_k) = (-1)^(sum_(i = 1)^k (k - i)|x_i| + binom(k, 2)) s ell_k(x_1, dots, x_k).
    $
    Then $ell_1^2 = 0$, $ell_1$ is a graded derivation of $ell_2$, and $ell_2$ satisfies the graded Jacobi identity up to the homotopy $[ell_1, ell_3]$. In particular, an $L_infinity$-algebra with $ell_k = 0$ for all $k >= 3$ is precisely a *differential graded Lie algebra (dgLa)*.
] <p9-bvq-prop-stasheff>

#proof[
  Because $D$ is an odd coderivation, $D^2 = frac(1, 2)[D, D]$ is again a coderivation of degree $+2$, hence vanishes on the entire coalgebra if and only if $pi_1 compose D^2 = 0$. Expanding $pi_1 compose (sum_p hat(b)_p) compose (sum_q hat(b)_q)$ on tensor length $n$ picks out exactly those terms where $hat(b)_q$ contracts $q$ factors to $1$ and $b_p$ consumes the resulting $n - q + 1 = p$ factors, producing the displayed Stasheff and higher Jacobi identities.

  For d#("\u{00E9}")calage, swapping $x_1, x_2$ in $b_2(s x_1, s x_2) = (-1)^(|x_1| + 1) s ell_2(x_1, x_2)$ multiplies the left side by $(-1)^((|x_1| - 1)(|x_2| - 1))$ and shifts the exponent from $|x_1| + 1$ to $|x_2| + 1$; the net ratio is $(-1)^((|x_1| - 1)(|x_2| - 1) + |x_1| - |x_2|) = -(-1)^(|x_1||x_2|)$, proving graded antisymmetry of $ell_2$ (and inductively of every $ell_k$). For $n = 1$, $b_1^2 = 0$ gives $ell_1^2 = 0$. For $n = 2$, substituting $b_1(s z) = s ell_1(z)$ and $b_2(s x, s y) = (-1)^(|x| + 1) s ell_2(x, y)$ into $b_1(b_2(s x, s y)) + b_2(b_1(s x), s y) + (-1)^(|x| - 1) b_2(s x, b_1(s y)) = 0$ yields $ell_1(ell_2(x, y)) = ell_2(ell_1(x), y) + (-1)^(|x|) ell_2(x, ell_1(y))$. For $n = 3$ with $b_3 = 0$, the cyclic unshuffle identity for $b_2 compose hat(b)_2 = 0$ reproduces the graded Jacobi identity for $ell_2$.
]

#definition("Maurer\u{2013}Cartan equation and gauge equivalence")[
  Let $(V, {ell_k})$ be an $L_infinity$-algebra equipped with a complete, separated descending filtration $V = cal(F)^1 V supset.eq cal(F)^2 V supset.eq dots$ compatible with all brackets ($ell_k(cal(F)^(i_1) V, dots, cal(F)^(i_k) V) subset.eq cal(F)^(i_1 + dots + i_k) V$), ensuring convergence of the formal power series below. An element $a in cal(F)^1 V^1$ (equivalently $s a in cal(F)^1 (V[1])^0$, degree $0$) satisfies the *Maurer--Cartan (MC) equation* if
  $
    op("MC")(a) := sum_(k = 1)^infinity frac(1, k!) ell_k(a, dots, a) = 0.
  $
  (Note that for $|a| = 1$, the d#("\u{00E9}")calage sign exponent $sum_(i = 1)^k (k - i) + binom(k, 2) = 2 binom(k, 2)$ is even, so $s op("MC")(a) = sum_(k >= 1) frac(1, k!) b_k(s a, dots, s a)$.) Given $a in op("MC")(V)$, the *infinitesimal gauge transformation* by a degree-$0$ parameter $lambda in cal(F)^1 V^0$ is
  $
    delta_lambda a := sum_(k = 0)^infinity frac(1, k!) ell_(k + 1)(a, dots, a, lambda) = sum_(k = 0)^infinity frac((-1)^k, k!) ell_(k + 1)(lambda, a, dots, a) =: ell_1^a(lambda)
  $
  (corresponding on $V[1]$ to $s delta_lambda a = sum_(k >= 0) frac(1, k!) b_(k + 1)(s a, dots, s a, s lambda)$, since for $(a, dots, a, lambda)$ the d#("\u{00E9}")calage exponent $binom(k + 1, 2) + binom(k + 1, 2)$ is even, while moving $lambda$ to the front introduces $(-1)^k$). Two Maurer--Cartan elements $a_0, a_1 in op("MC")(V)$ are *gauge equivalent* if there exists a formal gauge path $a(t) in op("MC")(V)[t]$ driven by $lambda(t) in cal(F)^1 V^0[t]$ satisfying $(dif / dif t) a(t) = ell_1^(a(t))(lambda(t))$ with $a(0) = a_0$ and $a(1) = a_1$.
] <p9-bvq-def-mc>

This algebraic machinery connects directly to Section 1. Suppose a graded vector space $V = V^0 plus.o V^1 plus.o V^2 plus.o V^3$ carries a nondegenerate graded-symmetric pairing $chevron.l dot.c, dot.c chevron.r$ of degree $-3$ (interpreting $V^0$ as gauge parameters, $V^1$ as classical fields, $V^2$ as equations of motion, and $V^3$ as Noether identities). Then $V[1]$ carries the graded-skew odd symplectic form $omega(s x, s y) := -(-1)^(|x|) chevron.l x, y chevron.r$ of degree $-1$, whose dual coordinate functions $(V[1])^*$ place ghosts in degree $+1$, fields in degree $0$, antifields in degree $-1$, and ghost-antifields in degree $-2$. For a *cyclic $L_infinity$-algebra*---meaning that the multilinear maps $(v_0, dots, v_k) |-> omega(v_0, b_k(v_1, dots, v_k))$ are graded-symmetric in all $k + 1$ arguments on $V[1]$ (equivalently, the coderivation $D$ is Hamiltonian with respect to $omega$)---the formal BV action
$
  S(a) := sum_(k = 1)^infinity frac(1, (k + 1)!) omega(s a, b_k(s a, dots, s a)) = sum_(k = 1)^infinity frac(1, (k + 1)!) chevron.l a, ell_k(a, dots, a) chevron.r
$
has degree $0$ and satisfies the Classical Master Equation $(S, S) = 0$ if and only if $D^2 = 0$; its Euler--Lagrange equation $delta S / delta a = 0$ is precisely the Maurer--Cartan equation $sum_(k >= 1) frac(1, k!) ell_k(a, dots, a) = 0$, and its gauge symmetries are precisely $delta_lambda a = ell_1^a(lambda)$.

To pass from an infinite-dimensional field theory $(V, d_V)$ to its effective theory on cohomology (or infrared modes) $H$, one uses the *Homotopy Transfer Theorem*, whose engine is the following purely algebraic lemma.

#lemma("Homological Perturbation Lemma")[
  Let $(H, d_H)$ and $(V, d_V)$ be cochain complexes equipped with a *strong deformation retract*: chain maps $i : H -> V$, $p : V -> H$, and a degree-$(-1)$ homotopy $h : V -> V$ satisfying $p i = op("id")_H$, $op("id")_V - i p = d_V h + h d_V$, and the side conditions $h^2 = 0$, $p h = 0$, $h i = 0$. Let $delta : V -> V$ be a degree-$+1$ perturbation such that $(d_V + delta)^2 = 0$ and $(op("id")_V + delta h)$ is invertible. Setting $Sigma := (op("id")_V + delta h)^(-1) delta$ (which expands as the Neumann series $Sigma = sum_(m = 0)^infinity (-1)^m delta (h delta)^m$ whenever $delta h$ is locally or topologically nilpotent), the perturbed data
  $
    d_H' := d_H + p Sigma i, quad i' := i - h Sigma i, quad p' := p - p Sigma h, quad h' := h - h Sigma h
  $
  define a strong deformation retract between $(H, d_H')$ and $(V, d_V + delta)$.
] <p9-bvq-lem-hpl>

#proof[
  From $(op("id")_V + delta h) Sigma = delta$ we get $Sigma = delta - delta h Sigma$, and checking $(op("id")_V + h delta)(op("id")_V - h Sigma) = op("id")_V + h(delta - Sigma - delta h Sigma) = op("id")_V$ (and similarly on the left) shows that $op("id")_V + h delta$ is invertible with inverse $op("id")_V - h Sigma$. Multiplying $(op("id")_V + h delta) h = h(op("id")_V + delta h)$ on both sides by inverses gives $h(op("id")_V + delta h)^(-1) = (op("id")_V + h delta)^(-1) h$, hence $Sigma (op("id")_V + h delta) = delta$ and $Sigma = delta - Sigma h delta$. Meanwhile $(d_V + delta)^2 = 0$ gives $d_V delta + delta d_V + delta^2 = 0$. Set $M := d_V Sigma + Sigma d_V + Sigma i p Sigma$. Substituting $i p = op("id")_V - d_V h - h d_V$ and multiplying on the left by $(op("id")_V + delta h)$ and on the right by $(op("id")_V + h delta)$ yields
  $
    (op("id")_V + delta h) M (op("id")_V + h delta) &= (op("id")_V + delta h) d_V delta + delta d_V (op("id")_V + h delta) + delta (op("id")_V - d_V h - h d_V) delta \
    &= d_V delta + delta d_V + delta^2 = 0.
  $
  Since both factors are invertible, $M = 0$. Consequently:
  - $(d_H')^2 = d_H^2 + d_H p Sigma i + p Sigma i d_H + p Sigma i p Sigma i = p (d_V Sigma + Sigma d_V + Sigma i p Sigma) i = p M i = 0$.
  - $(d_V + delta) i' - i' d_H' = (i d_H + Sigma i - (op("id")_V - i p - h d_V) Sigma i) - (i d_H + i p Sigma i - h Sigma (d_V + i p Sigma) i) = h M i = 0$ (and symmetrically $p' (d_V + delta) = d_H' p'$).
  - $p' i' = p i = op("id")_H$ directly from $p h = 0$, $h i = 0$, $h^2 = 0$, and the perturbed side conditions $(h')^2 = 0$, $p' h' = 0$, $h' i' = 0$ follow immediately from $h' = h(op("id")_V - Sigma h) = (op("id")_V - h Sigma) h$.
  - Finally, using $d_V h + h d_V = op("id")_V - i p$, $delta - delta h Sigma = Sigma$, $delta - Sigma h delta = Sigma$, and $d_V Sigma + Sigma d_V = -Sigma i p Sigma$ (from $M = 0$),
    $
      (d_V + delta) h' + h' (d_V + delta) &= op("id")_V - i p + (op("id")_V - d_V h) Sigma h + h Sigma (op("id")_V - h d_V) \
      &= op("id")_V - i p + i p Sigma h + h Sigma i p - h Sigma i p Sigma h = op("id")_V - i' p'.
    $
]

#theorem("Homotopy Transfer Theorem and tree-level Feynman expansion")[
  Let $(i, p, h)$ be a strong deformation retract from $(V, d_V)$ onto $(H, d_H)$. Every $A_infinity$-structure ${b_k}$ (resp. $L_infinity$-structure) on $V$ with $b_1 = d_V$ transfers to an $A_infinity$-structure ${tilde(b)_k}$ (resp. $L_infinity$-structure) on $H$ with $tilde(b)_1 = d_H$, together with an $A_infinity$- (resp. $L_infinity$-) quasi-isomorphism $I : H arrow.r.squiggly V$ extending $i$. When $V$ is a dg associative algebra (resp. dgLa) with shifted binary operation $b_2$ on $V[1]$, the transferred $n$-ary operation $tilde(b)_n$ is given by a sum over *rooted planar binary trees* with $n$ leaves for $A_infinity$ (resp. *rooted non-planar binary trees* with $n$ labeled leaves, summing over unshuffles or weighting by $1 / |op("Aut")(T)|$, for $L_infinity$): place $i$ on every leaf, $b_2$ on every internal trivalent vertex, the homotopy *propagator* $-h$ on every internal edge (with the tensor Koszul signs induced by $H_T$), and $p$ on the root.
] <p9-bvq-thm-htt>

#proof-sketch[
  Lift the retract $(i, p, h)$ from $V[1]$ to the bar coalgebra $overline(T)^c(V[1])$ via $i_T := plus.o.big_(n >= 1) i^(times.o n)$, $p_T := plus.o.big_(n >= 1) p^(times.o n)$, and the tensor-trick homotopy
  $
    H_T|_(V[1]^(times.o n)) := sum_(j = 1)^n (i p)^(times.o (j - 1)) times.o h times.o op("id")^(times.o (n - j)),
  $
  which preserves the side conditions and satisfies $op("id") - i_T p_T = hat(d)_V H_T + H_T hat(d)_V$. Treat the higher operations $delta := sum_(k >= 2) hat(b)_k$ as a perturbation of $hat(d)_V$: since each $hat(b)_k$ ($k >= 2$) strictly decreases tensor length by $k - 1 >= 1$, the operator $delta H_T$ is locally nilpotent on every finite tensor length $n$, so @p9-bvq-lem-hpl applies directly. Expanding $d_H' = hat(d)_H + sum_(m >= 0) (-1)^m p_T delta (H_T delta)^m i_T$ and projecting to $H[1]$ gives the $n$-ary operation $tilde(b)_n$ as a sum over rooted planar trees with $n$ leaves, vertices labeled by $b_k$, and $m$ internal edges labeled by $-h$ (tree-level Feynman diagrams). Verifying that $d_H'$ remains a coderivation and $i'$ a coalgebra morphism invokes the coalgebra perturbation theorem of Huebschmann--Kadeishvili and Berglund; symmetrizing $H_T$ over $S_n$ produces the $L_infinity$ case on $overline(S)^c(V[1])$.
]

== Weyl Quantization, Moyal Star Product, and Kontsevich Deformation Quantization <p9-bvq-sec-deformation>

Rather than building a Hilbert space at the outset, *deformation quantization* (Bayen--Flato--Fronsdal--Lichnerowicz--Sternheimer, 1978) quantizes the *algebra of classical observables* directly by deforming pointwise multiplication on $C^infinity(M)$ into an associative, noncommutative formal product whose first-order commutator reproduces the Poisson bracket.

Consider first Euclidean phase space $RR^(2 n) = T^* RR^n$ with coordinates $(q, p) in RR^n times RR^n$, symplectic form $omega_0 = sum_(j = 1)^n dif q^j and dif p_j$, and canonical Poisson bracket ${f, g} = sum_(j = 1)^n ((partial f / partial q^j)(partial g / partial p_j) - (partial f / partial p_j)(partial g / partial q^j))$ so that ${q^j, p_k} = delta_k^j$ (#part-ref(<dg-extE-sec-hamiltonian>, [Part IX, Extended Note 5])). On $L^2(RR^n)$, the Schr#("\u{00F6}")dinger operators $(Q_j psi)(x) = x_j psi(x)$ and $(P_j psi)(x) = -i planck partial_(x_j) psi(x)$ obey $[Q_j, P_k] = i planck delta_(j k) I$.

#definition("Weyl quantization on Euclidean phase space")[
  For a Schwartz symbol $f in cal(S)(RR^(2 n))$ (#part-ref(<cha-c05>, [Part VII, Chapter 5]); #part-ref(<cha-c06>, [Part VII, Chapter 6])) and $planck > 0$, the *Weyl quantization* $op("Op")_(planck)^W(f) : cal(S)(RR^n) -> cal(S)(RR^n)$ is the integral operator
  $
    (op("Op")_(planck)^W(f) psi)(x) := frac(1, (2 pi planck)^n) integral_(RR^n) integral_(RR^n) e^((i / planck) chevron.l x - y, p chevron.r) f(frac(x + y, 2), p) psi(y) dif y dif p.
  $
  Its Schwartz kernel is $K_f(x, y) = (2 pi planck)^(-n) integral_(RR^n) e^((i / planck) chevron.l x - y, p chevron.r) f((x + y) / 2, p) dif p$, which satisfies $overline(K_f(y, x)) = K_(overline(f))(x, y)$, so $op("Op")_(planck)^W(f)^* = op("Op")_(planck)^W(overline(f))$ and real symbols quantize to symmetric operators (#part-ref(<p5-note-operators>, [Part VI, Extended Note 4])).
] <p9-bvq-def-weyl>

Extending $op("Op")_(planck)^W$ by duality to tempered symbols $cal(S)'(RR^(2 n))$ (in particular polynomials, via distributional kernels), integration by parts verifies $op("Op")_(planck)^W(q^j) = Q_j$, $op("Op")_(planck)^W(p_j) = P_j$, and the symmetric Weyl ordering $op("Op")_(planck)^W(q^j p_j) = frac(1, 2)(Q_j P_j + P_j Q_j)$. Inverting the partial Fourier transform recovers any Schwartz symbol from its kernel via the *Wigner inversion formula* $h(q, p) = integral_(RR^n) e^(-(i / planck) chevron.l v, p chevron.r) K_h(q + v / 2, q - v / 2) dif v$.

#theorem("Moyal\u{2013}Weyl star product and formal associativity")[
  + For $f, g in cal(S)(RR^(2 n))$, the operator composition $op("Op")_(planck)^W(f) compose op("Op")_(planck)^W(g) = op("Op")_(planck)^W(f star_(planck) g)$ is represented by the *Moyal--Weyl star product*
    $
      (f star_(planck) g)(q, p) &= frac(1, (pi planck)^(2 n)) integral_(RR^(4 n)) e^((2 i / planck)(chevron.l q_1 - q, p_2 - p chevron.r - chevron.l q_2 - q, p_1 - p chevron.r)) \
      &quad dot.c f(q_1, p_1) g(q_2, p_2) dif q_1 dif p_1 dif q_2 dif p_2.
    $
  + For $f, g in cal(S)(RR^(2 n))$, as $planck -> 0^+$ the integral admits the *asymptotic* expansion
    $
      f star_(planck) g tilde.op sum_(k = 0)^infinity frac(1, k!) (frac(i planck, 2))^k mu(P^k(f times.o g)) = f g + frac(i planck, 2) {f, g} + O(planck^2),
    $
    where $mu(u times.o v) := u v$ and $P := sum_(j = 1)^n (partial_(q^j) times.o partial_(p_j) - partial_(p_j) times.o partial_(q^j))$.
  + Taken as an exact formal power series on $C^infinity(RR^(2 n))[[planck]]$, the product $f star_(planck) g := mu compose exp((i planck / 2) P)(f times.o g)$ is strictly associative, with Moyal commutator $(i planck)^(-1)(f star_(planck) g - g star_(planck) f) = {f, g} + O(planck^2)$.
] <p9-bvq-thm-moyal>

#proof[
  *(1)* The kernel of $op("Op")_(planck)^W(f) compose op("Op")_(planck)^W(g)$ is $K_(f star g)(x, y) = integral_(RR^n) K_f(x, z) K_g(z, y) dif z$. Applying Wigner inversion at $x = q + v / 2$, $y = q - v / 2$ yields
  $
    (f star_(planck) g)(q, p) = frac(1, (2 pi planck)^(2 n)) integral_(RR^(4 n)) e^((i / planck) Phi) f(frac(x + z, 2), p_1) g(frac(z + y, 2), p_2) dif v dif z dif p_1 dif p_2,
  $
  with phase $Phi = chevron.l x - z, p_1 chevron.r + chevron.l z - y, p_2 chevron.r - chevron.l v, p chevron.r$. Change variables to $q_1 = (x + z) / 2$ and $q_2 = (z + y) / 2$, so that $z = q_1 + q_2 - q$ and $v = 2(q_1 - q_2)$ with Jacobian $|det partial(v, z) / partial(q_1, q_2)| = 2^(2 n)$. Substituting $x - z = 2(q - q_2)$ and $z - y = 2(q_1 - q)$ simplifies the phase identically to $Phi = 2 chevron.l q_1 - q, p_2 - p chevron.r - 2 chevron.l q_2 - q, p_1 - p chevron.r$, while $2^(2 n) / (2 pi planck)^(2 n) = (pi planck)^(-2 n)$, establishing (1).

  *(2)* Setting $u_1 = (q_1 - q, p_1 - p)$ and $u_2 = (q_2 - q, p_2 - p)$ and applying stationary phase at the unique nondegenerate critical point $u_1 = u_2 = 0$ (where the inverse Hessian of $2(x_1 dot.c xi_2 - x_2 dot.c xi_1)$ contracts $x_1$ with $xi_2$ at weight $i planck / 2$ and $x_2$ with $xi_1$ at weight $-i planck / 2$) produces the asymptotic bidifferential series $sum_(k >= 0) (k!)^(-1) (i planck / 2)^k mu(P^k(f times.o g))$.

  *(3)* On $C^infinity(RR^(2 n))^(times.o 3)$, let $P_(1 2), P_(1 3), P_(2 3)$ apply $P$ to the indicated tensor slots. Because $P$ has constant coefficients, $P_(1 2), P_(1 3), P_(2 3)$ pairwise commute. By the Leibniz rule for first-order derivatives, $P compose (mu times.o op("id")) = (mu times.o op("id")) compose (P_(1 3) + P_(2 3))$ and $P compose (op("id") times.o mu) = (op("id") times.o mu) compose (P_(1 2) + P_(1 3))$. Letting $mu_3(f times.o g times.o h) := f g h$, it follows immediately that
  $
    (f star_(planck) g) star_(planck) h &= mu_3 compose exp(frac(i planck, 2)(P_(1 3) + P_(2 3))) exp(frac(i planck, 2) P_(1 2))(f times.o g times.o h) \
    &= mu_3 compose exp(frac(i planck, 2)(P_(1 2) + P_(1 3) + P_(2 3)))(f times.o g times.o h),
  $
  and $f star_(planck) (g star_(planck) h)$ evaluates to the identical operator. Letting $tau(u times.o v) := v times.o u$ denote the tensor flip, we have $P compose tau = -tau compose P$ and $mu compose tau = mu$, so $mu(P^k(g times.o f)) = (-1)^k mu(P^k(f times.o g))$; hence the odd powers of $planck$ double in the commutator while even powers cancel, giving $(i planck)^(-1)(f star_(planck) g - g star_(planck) f) = {f, g} + O(planck^2)$.
]

Now generalize from $RR^(2 n)$ to an arbitrary smooth *Poisson manifold* $(M, pi)$, where $pi in Gamma(Lambda^2 T M)$ is a bivector field whose *Schouten--Nijenhuis bracket* vanishes, $[pi, pi]_S = 0$, equivalently ${f, g} := pi(dif f, dif g)$ satisfies the Jacobi identity and Leibniz rule (every symplectic manifold is Poisson with $pi = omega^(-1)$, while degenerate Poisson brackets arise on $frak(g)^*$ and in integrable systems).

#definition("Formal deformation quantization (star product)")[
  A *formal star product* on a Poisson manifold $(M, pi)$ is a $CC[[planck]]$-bilinear associative product $star_(planck)$ on $C^infinity(M)[[planck]]$ of the form
  $
    f star_(planck) g = f g + sum_(k = 1)^infinity planck^k B_k(f, g),
  $
  where each $B_k$ is a bidifferential operator, $1 star_(planck) f = f star_(planck) 1 = f$, and $B_1(f, g) - B_1(g, f) = i {f, g}$ (so $f star_(planck) g - g star_(planck) f = i planck {f, g} + O(planck^2)$). Two star products $star_(planck)$ and $star'_(planck)$ are *gauge equivalent* if there exists $T = op("id") + sum_(k >= 1) planck^k T_k$ (with differential operators $T_k$ annihilating constants) such that $T(f star_(planck) g) = T(f) star'_(planck) T(g)$.
] <p9-bvq-def-star-product>

Deformation quantization is governed by two differential graded Lie algebras associated to $M$:
+ *Polyvector fields:* $cal(T)_("poly")^bullet(M) := plus.o.big_(k >= -1) Gamma(Lambda^(k + 1) T M)$ (so $(k + 1)$-vectors lie in degree $k$), with zero differential $d = 0$ and the *Kontsevich Schouten--Nijenhuis bracket* $[P, Q]_S := (-1)^(p q) [P, Q]_S^("std")$ for $P in cal(T)_("poly")^p(M)$ and $Q in cal(T)_("poly")^q(M)$ (sign-twisted from the standard left-derivation Schouten bracket so that $[X, Y]_S = [X, Y]$, $[X, u]_S = X(u)$, and $[X and Y, u]_S = X(u) Y - Y(u) X$, matching the Gerstenhaber bracket below on cohomology). A degree-$1$ formal series $pi_(planck) = sum_(k >= 1) planck^k pi_k in planck cal(T)_("poly")^1(M)[[planck]]$ solves the Maurer--Cartan equation if and only if $[pi_(planck), pi_(planck)]_S = 0$, i.e., $pi_(planck)$ is a *formal Poisson structure*.
+ *Polydifferential operators:* $cal(D)_("poly")^bullet(M) := plus.o.big_(k >= -1) op("Diff")_("poly")^(k + 1)(M)$ (normalized polydifferential operators vanishing on constants, with $(k + 1)$-differential operators in degree $k$), equipped with the *Gerstenhaber bracket* $[P, Q]_G := P compose Q - (-1)^(p q) Q compose P$, where for $P in cal(D)_("poly")^p(M)$ and $Q in cal(D)_("poly")^q(M)$,
  $
    (P compose Q)(f_0, dots, f_(p + q)) := sum_(j = 0)^p (-1)^(j q) P(f_0, dots, f_(j - 1), Q(f_j, dots, f_(j + q)), f_(j + q + 1), dots, f_(p + q)),
  $
  and the *Hochschild differential* $d_H := [mu_0, dot.c]_G$ determined by pointwise multiplication $mu_0(f, g) = f g$.

#proposition("Star products as Maurer\u{2013}Cartan elements")[
  A formal series of normalized bidifferential operators $B = sum_(k >= 1) planck^k B_k in planck cal(D)_("poly")^1(M)[[planck]]$ defines a normalized associative formal deformation $mu := mu_0 + B$ of pointwise multiplication if and only if $B$ solves the Maurer--Cartan equation in the $planck$-adically complete dgLa $(planck cal(D)_("poly")^bullet(M)[[planck]], d_H, [dot.c, dot.c]_G)$:
  $
    d_H B + frac(1, 2) [B, B]_G = 0.
  $
  Such a deformation is a formal star product quantizing a fixed Poisson structure $pi$ if and only if in addition $B_1(f, g) - B_1(g, f) = i {f, g}$. Moreover, gauge equivalence of Maurer--Cartan elements under $exp(X)$ for $X in planck cal(D)_("poly")^0(M)[[planck]]$ coincides with gauge equivalence of star products.
] <p9-bvq-prop-star-mc>

#proof[
  For any degree-$1$ bidifferential operator $mu$, the circle product gives $(mu compose mu)(f, g, h) = mu(mu(f, g), h) - mu(f, mu(g, h))$, and $[mu, mu]_G = mu compose mu - (-1)^(1 dot.c 1) mu compose mu = 2 (mu compose mu)$. Hence $mu = mu_0 + B$ is associative if and only if $frac(1, 2)[mu_0 + B, mu_0 + B]_G = 0$. Expanding and using $[mu_0, mu_0]_G = 0$ (associativity of pointwise multiplication) yields $[mu_0, B]_G + frac(1, 2)[B, B]_G = d_H B + frac(1, 2)[B, B]_G = 0$. For $X in planck cal(D)_("poly")^0(M)[[planck]]$, the exponential gauge action $T = exp(X)$ conjugates $mu$ to $T compose mu compose (T^(-1) times.o T^(-1))$, matching @p9-bvq-def-star-product.
]

The classical *Hochschild--Kostant--Rosenberg (HKR) map* $cal(U)_1 : cal(T)_("poly")^bullet(M) -> cal(D)_("poly")^bullet(M)$, defined by antisymmetrization $cal(U)_1(xi_0 and dots and xi_k)(f_0, dots, f_k) := ((k + 1)!)^(-1) sum_(sigma in S_(k + 1)) op("sgn")(sigma) xi_(sigma(0))(f_0) dots xi_(sigma(k))(f_k)$, is a quasi-isomorphism of cochain complexes inducing an isomorphism of graded Lie algebras on cohomology $H^bullet(cal(D)_("poly")(M), d_H) tilde.equiv cal(T)_("poly")^bullet(M)$ (under the Kontsevich Schouten--Nijenhuis convention above). However, $cal(U)_1$ fails to preserve the Lie brackets at the cochain level. Kontsevich proved that the failure can be corrected to all orders by an $L_infinity$-morphism.

#theorem("Kontsevich Formality Theorem and classification of star products")[
  For every smooth manifold $M$, there exists an $L_infinity$-quasi-isomorphism $cal(U) = {cal(U)_n}_(n >= 1) : cal(T)_("poly")^bullet(M) arrow.r.squiggly cal(D)_("poly")^bullet(M)$ whose linear component $cal(U)_1$ is the HKR map. Consequently, $cal(U)$ induces a bijection on Maurer--Cartan moduli spaces:
  $
    op("MC")(planck cal(T)_("poly")^bullet(M)[[planck]]) / "gauge" arrow.r^(tilde.op) op("MC")(planck cal(D)_("poly")^bullet(M)[[planck]]) / "gauge".
  $
  In particular, every Poisson manifold $(M, pi)$ admits a formal deformation quantization (sending $pi_(planck) = i planck pi$ to a star product with $B_1(f, g) = cal(U)_1(i pi)(f, g) = frac(i, 2){f, g}$), and gauge equivalence classes of star products correspond bijectively to equivalence classes of formal Poisson structures $pi_(planck) = i planck pi_1 + (i planck)^2 pi_2 + dots$.
] <p9-bvq-thm-kontsevich>

#proof-sketch[
  *Step 1 (Local formality on $RR^d$):* Kontsevich constructs the Taylor components $cal(U)_n(alpha_1, dots, alpha_n)$ explicitly as sums over *admissible directed graphs* $Gamma$ with $n$ aerial vertices in the upper half-plane $HH$ (decorated by polyvectors $alpha_j$) and $m$ boundary vertices on $RR = partial HH$ (decorated by functions $f_r$). Each graph contributes a polydifferential operator $B_Gamma(alpha_1, dots, alpha_n)$ weighted by the integral $w_Gamma := (2 pi)^(-(2 n + m - 2)) integral_(C_(n, m)^+) and.big_(e in E(Gamma)) dif phi_e$ over the compactified Fulton--MacPherson configuration space $C_(n, m)^+$ of $n$ distinct points in $HH$ and $m$ ordered points on $RR$ modulo the $2$-dimensional group of positive affine transformations $z |-> a z + b$ ($a > 0, b in RR$), which has real dimension $2 n + m - 2$. For a directed edge $e = (z -> w)$ from an aerial source $z in HH$ to a target $w in HH union RR$, the *hyperbolic angle function* is $phi_e(z, w) := arg((w - z) / (w - overline(z)))$ (so $dif phi_e$ is a $1$-form). Applying Stokes' theorem on the boundary strata of $C_(n, m)^+$ (where clusters of points collide in $HH$ or approach $RR$) yields precisely the $L_infinity$-morphism equations $D_(cal(D)) compose cal(U) = cal(U) compose D_(cal(T))$.

  *Step 2 (Globalization and MC invariance):* Passing from $RR^d$ to an arbitrary smooth manifold $M$ invokes formal geometry (Fedosov--Gelfand--Kazhdan flat connections on the bundle of formal coordinate jets, established by Kontsevich and Dolgushev) to glue the local $L_infinity$-quasi-isomorphism covariantly. Finally, the Goldman--Millson / Getzler invariance theorem for filtered $L_infinity$-quasi-isomorphisms (proved using @p9-bvq-thm-htt) implies that $cal(U)$ induces a bijection on Maurer--Cartan sets modulo gauge equivalence.
]

#remark("Poisson sigma model and the BV origin of Kontsevich graphs")[
  Cattaneo and Felder (2000) revealed a deep bridge to Section 1: Kontsevich's universal star-product formula $(f star_(planck) g)(x)$ is the normalized perturbative BV path-integral expectation value $chevron.l f(X(0)) g(X(1)) chevron.r_(X(infinity) = x)$ of a two-dimensional topological field theory---the *Poisson sigma model* on the disk---conditioned at a third boundary marked point $X(infinity) = x$, whose BV propagator is the hyperbolic angle $1$-form $dif phi_e$ and whose interaction vertices encode the Poisson bivector $pi$.
] <p9-bvq-rem-poisson-sigma>

== Kostant--Souriau Geometric Quantization and the Kirillov Orbit Method <p9-bvq-sec-geom-quant>

While deformation quantization constructs an abstract algebra of quantum observables, *geometric quantization* (Kostant, Souriau, Kirillov) constructs an actual *Hilbert space* $cal(H)$ and a representation of classical observables as operators on $cal(H)$ from the intrinsic geometry of a symplectic manifold $(M, omega)$.

#definition("Prequantum line bundle and Kostant\u{2013}Souriau prequantization")[
  Let $(M, omega)$ be a $2 n$-dimensional symplectic manifold with Hamiltonian vector fields defined by $i_(X_f) omega = dif f$ and Poisson bracket ${f, g} = omega(X_f, X_g)$ (#part-ref(<dg-extE-sec-hamiltonian>, [Part IX, Extended Note 5])). A *prequantum line bundle* over $(M, omega)$ at parameter $planck > 0$ is a Hermitian complex line bundle $(L, h) -> M$ equipped with a unitary connection $nabla$ whose skew-Hermitian curvature $2$-form satisfies
  $
    F_nabla = -frac(i, planck) omega quad ("so its Chern\u{2013}Weil curvature is " frac(i, 2 pi) F_nabla = +frac(omega, 2 pi planck)).
  $
  The *prequantum Hilbert space* is $cal(H)_("pre") := L^2(M, L; omega^n / n!)$, and the *Kostant--Souriau prequantization operator* associated to $f in C^infinity(M; RR)$ is
  $
    Q(f) := i planck nabla_(X_f) + f.
  $
] <p9-bvq-def-prequant>

#remark("Curvature normalization and sign conventions")[
  With the Part IX Chern--Weil convention $c_1(L) = [(i / (2 pi)) F_nabla]$ (#part-ref(<dg-extE-sec-holonomy-classes>, [Part IX, Extended Note 5])), $F_nabla = -(i / planck) omega$ gives $c_1(L) = +[omega / (2 pi planck)]$ (at $planck = 1$, $c_1(L) = +[omega / (2 pi)]$), so positive symplectic forms correspond to positive (ample) holomorphic line bundles. Under the identification $op("Lie")(op("U")(1)) tilde.equiv RR$ via $t |-> e^(2 pi i t)$, the corresponding normalized real curvature $2$-form is $F_nabla / (2 pi i) = -omega / (2 pi planck)$ (while $(i / (2 pi)) F_nabla = +omega / (2 pi planck)$). Reversing the sign in $Q(f) = plus.minus i planck nabla_(X_f) + f$ reverses both the curvature sign $F_nabla = minus.plus (i / planck) omega$ and the commutator sign $[Q(f), Q(g)] = minus.plus i planck Q({f, g})$; in all conventions, the Weil integrality condition at $planck = 1$ is $[omega / (2 pi)] in H^2(M; ZZ)$.
] <p9-bvq-rem-curv-conv>

#proposition("Kostant\u{2013}Souriau Lie algebra representation")[
  On smooth compactly supported sections $Gamma_c(M, L)$, the prequantization map $f |-> Q(f)$ satisfies $Q(1) = op("id")$, each $Q(f)$ is symmetric for real-valued $f$, and for all $f, g in C^infinity(M)$,
  $
    [Q(f), Q(g)] = -i planck Q({f, g}),
  $
  so that $f |-> (i / planck) Q(f)$ is a Lie algebra representation by skew-symmetric operators.
] <p9-bvq-prop-ks-rep>

#proof[
  Because $nabla$ is unitary and the Hamiltonian flow of $X_f$ preserves the Liouville volume form $omega^n / n!$ (by Cartan's formula $cal(L)_(X_f) omega = 0$), integrating $X_f h(s_1, s_2) = h(nabla_(X_f) s_1, s_2) + h(s_1, nabla_(X_f) s_2)$ over $M$ yields $chevron.l i planck nabla_(X_f) s_1, s_2 chevron.r = chevron.l s_1, i planck nabla_(X_f) s_2 chevron.r$, proving symmetry of $Q(f)$.

  For the commutator, recall first that $[X_f, X_g] = -X_({f, g})$: indeed, for any $u in C^infinity(M)$, the Jacobi identity gives $[X_f, X_g](u) = {{u, g}, f} - {{u, f}, g} = -{u, {f, g}} = -X_({f, g})(u)$. Using $[nabla_(X_f), nabla_(X_g)] = nabla_([X_f, X_g]) + F_nabla(X_f, X_g)$ and $X_f(g) - X_g(f) = {g, f} - {f, g} = -2 {f, g}$, we compute
  $
    [Q(f), Q(g)] &= -planck^2 [nabla_(X_f), nabla_(X_g)] + i planck (X_f(g) - X_g(f)) \
    &= planck^2 nabla_(X_({f, g})) - planck^2 (-frac(i, planck) omega(X_f, X_g)) - 2 i planck {f, g} \
    &= planck^2 nabla_(X_({f, g})) - i planck {f, g} = -i planck (i planck nabla_(X_({f, g})) + {f, g}) = -i planck Q({f, g}).
  $
]

#theorem("Weil integrality theorem")[
  A symplectic manifold $(M, omega)$ admits a prequantum Hermitian line bundle $(L, h, nabla)$ with curvature $F_nabla = -(i / planck) omega$ if and only if the de Rham cohomology class $[omega / (2 pi planck)] in H^2_("dR")(M; RR)$ (#part-ref(<dg-ch07>, [Part IX, Chapter 7])) lies in the image of the integral cohomology homomorphism $H^2(M; ZZ) -> H^2_("dR")(M; RR)$ (at $planck = 1$: $[omega / (2 pi)] in H^2(M; ZZ)$). When this holds, isomorphism classes of prequantum bundles with unitary connection form a torsor over $H^1(M; op("U")(1))$ (which is isomorphic to $op("Hom")(pi_1(M), op("U")(1))$ when $M$ is connected, and a product over connected components in general).
] <p9-bvq-thm-weil>

#proof-sketch[
  Necessity follows immediately from Chern--Weil theory (#part-ref(<dg-extE-sec-holonomy-classes>, [Part IX, Extended Note 5])): $c_1(L) = [(i / (2 pi)) F_nabla] = +[omega / (2 pi planck)]$ is integral. For sufficiency, choose a good open cover ${U_alpha}$ of $M$ (all nonempty finite intersections contractible). By the Poincar#("\u{00E9}") lemma, $omega|_(U_alpha) = dif theta_alpha$ on each $U_alpha$, and on $U_(alpha beta) := U_alpha inter U_beta$ we have $theta_beta - theta_alpha = dif f_(alpha beta)$ for smooth $f_(alpha beta) : U_(alpha beta) -> RR$. On triple overlaps $U_(alpha beta gamma)$, the constants $c_(alpha beta gamma) := (2 pi planck)^(-1)(f_(alpha beta) + f_(beta gamma) + f_(gamma alpha))$ form a #("\u{010C}")ech $2$-cocycle representing $[omega / (2 pi planck)]$. By the #("\u{010C}")ech--de Rham isomorphism (#part-ref(<p5-note-derived>, [Part V, Extended Note 3])), integrality allows modifying $f_(alpha beta)$ by constants so that $c_(alpha beta gamma) in ZZ$. Then $g_(alpha beta) := exp(-(i / planck) f_(alpha beta)) : U_(alpha beta) -> op("U")(1)$ satisfies the cocycle identity $g_(alpha beta) g_(beta gamma) g_(gamma alpha) = 1$, defining $(L, h)$ via local unitary frames $s_beta = g_(alpha beta) s_alpha$ with local connection $1$-forms $A_alpha := -(i / planck) theta_alpha$ glued consistently via $A_beta - A_alpha = -(i / planck) dif f_(alpha beta) = g_(alpha beta)^(-1) dif g_(alpha beta)$ and curvature $F_nabla = dif A_alpha = -(i / planck) omega$. Two choices differ by a flat unitary line bundle, classified by $H^1(M; op("U")(1))$.
]

The prequantum space $cal(H)_("pre") = L^2(M, L)$ is too large: on $T^* RR^n$, sections depend on *both* $q$ and $p$, violating the irreducibility of the Schr#("\u{00F6}")dinger representation. Cutting the number of variables in half requires a *polarization*.

#definition("Real and K\u{00E4}hler polarizations")[
  A *(complex) polarization* of $(M^(2 n), omega)$ is a smooth complex subbundle $cal(P) subset.eq T^CC M$ of complex rank $n$ that is *Lagrangian* ($omega|_(cal(P) times cal(P)) = 0$), *involutive* ($[Gamma(cal(P)), Gamma(cal(P))] subset.eq Gamma(cal(P))$), and satisfies $op("rank")(cal(P) inter overline(cal(P))) = "const"$. A section $s in Gamma(M, L)$ is *polarized* if $nabla_X s = 0$ for all $X in Gamma(cal(P))$. Two fundamental extreme cases are:
  + *Real polarization* ($cal(P) = overline(cal(P))$): $cal(P)$ is the complexification of a real Lagrangian foliation (e.g., the vertical polarization $cal(P) = op("span"){partial_(p_1), dots, partial_(p_n)}$ on $T^* Q$). On $T^* RR^n$ with $theta = -sum_j p_j dif q^j$ and $nabla = dif - (i / planck) theta = dif + (i / planck) sum_j p_j dif q^j$, polarized sections are functions $psi(q)$ of position alone, and $Q(q^j) psi = q^j psi$, $Q(p_j) psi = i planck partial_(q^j) psi$ realize the Schr#("\u{00F6}")dinger representation (conjugate to Section 3 under $psi |-> overline(psi)$, matching $[Q(q^j), Q(p_k)] = -i planck delta_k^j$).
  + *K#("\u{00E4}")hler polarization* ($cal(P) inter overline(cal(P)) = {0}$ and $i omega(v, overline(v)) > 0$ for nonzero $v in cal(P)$): equivalently, $cal(P) = T^(0, 1) M$ for a compatible K#("\u{00E4}")hler structure $(M, omega, J, g)$ (#part-ref(<dg-extC-sec-kahler>, [Part IX, Extended Note 3])) with $-i omega(w, overline(w)) > 0$ on $T^(1, 0) M$ (as for $omega = +i dif z and dif overline(z)$). Because $F_nabla^(0, 2) = -(i / planck) omega|_(cal(P) times cal(P)) = 0$, the $(0, 1)$-connection $nabla^(0, 1)$ endows $L$ with a positive holomorphic structure, and the polarized sections are the *holomorphic sections* $H^0(M, L)$.
] <p9-bvq-def-polarization>

Even with a polarization, polarized sections lack a canonical $L^2$-inner product in the real case and miss zero-point energy shifts in the K#("\u{00E4}")hler case. The *metaplectic (half-form) correction* fixes both: let $K_(cal(P)) := { alpha in Lambda^n(T^(CC *) M) : i_X alpha = 0 " for all " X in cal(P) }$ be the *canonical bundle* of $cal(P)$ (for $cal(P) = T^(0, 1) M$, $K_(cal(P)) = Lambda^(n, 0) T^* M$ is the holomorphic canonical bundle $K_M$). A *metaplectic structure* (lifting the symplectic frame bundle to the double cover $op("Mp")(2 n, RR) -> op("Sp")(2 n, RR)$, obstructed only by $c_1(K_(cal(P))) equiv 0 mod 2$) selects a square-root line bundle $K_(cal(P))^(1 / 2)$. Together with the Bott partial connection $cal(L)_X$ along $cal(P)$ on $K_(cal(P))^(1 / 2)$, the prequantum connection induces an invariant *combined partial connection* $nabla_X^(cal(P))(s times.o nu) := (nabla_X s) times.o nu + s times.o cal(L)_X nu$ on $L times.o K_(cal(P))^(1 / 2)$; polarized half-form sections satisfy $nabla_X^(cal(P)) sigma = 0$ for all $X in Gamma(cal(P))$, and any observable $f$ whose flow preserves $cal(P)$ acts invariantly by
$
  Q_("half")(f)(s times.o nu) := (Q(f) s) times.o nu + i planck s times.o cal(L)_(X_f) nu.
$

#example("Metaplectic zero-point energy of the harmonic oscillator")[
  On $RR^2$ with standard complex coordinate $z = (q + i p) / sqrt(2)$, we have $omega = dif q and dif p = i dif z and dif overline(z)$ (positive for $cal(P) = T^(0, 1) CC = op("span"){partial_(overline(z))}$ since $i omega(partial_(overline(z)), partial_z) = +1 > 0$), potential $theta = (i / 2)(z dif overline(z) - overline(z) dif z)$, and $nabla = dif - (i / planck) theta = dif + (2 planck)^(-1)(z dif overline(z) - overline(z) dif z)$. In the K#("\u{00E4}")hler polarization $cal(P)$, the condition $nabla_(partial_(overline(z))) s = (partial_(overline(z)) + z / (2 planck)) s = 0$ produces the *Bargmann--Fock space* of sections $s(z, overline(z)) = f(z) e^(-|z|^2 / (2 planck))$ with $f$ holomorphic. For the harmonic oscillator $H = frac(1, 2)(q^2 + p^2) = |z|^2$, the Hamiltonian vector field is $X_H = -i z partial_z + i overline(z) partial_(overline(z))$. On $s_m := z^m e^(-|z|^2 / (2 planck))$ ($m >= 0$),
  $
    Q(H) s_m = (i planck (-i z (partial_z - overline(z) / (2 planck))) + |z|^2) s_m = planck m s_m,
  $
  which omits the vacuum energy. Including the holomorphic half-form $nu = sqrt(dif z) in K_(cal(P))^(1 / 2)$, we compute $cal(L)_(X_H)(dif z) = dif(-i z) = -i dif z$, hence $cal(L)_(X_H)(sqrt(dif z)) = -(i / 2) sqrt(dif z)$, and therefore
  $
    Q_("half")(H)(s_m times.o sqrt(dif z)) &= (planck m + i planck dot.c (-frac(i, 2)))(s_m times.o sqrt(dif z)) \
    &= planck (m + frac(1, 2))(s_m times.o sqrt(dif z)),
  $
  reproducing the exact quantum spectrum.
] <p9-bvq-ex-harmonic-osc>

The deepest interaction between geometric quantization and representation theory (#part-ref(<co4-unit-lie>, [Part IX, Chapter 8]); #part-ref(<p5-note-lie-reps>, [Part IX, Extended Note 6])) occurs on *coadjoint orbits*. Let $G$ be a Lie group with Lie algebra $frak(g)$, dual $frak(g)^*$, and coadjoint action $(op("Ad")_g^* xi)(X) := xi(op("Ad")_(g^(-1)) X)$ (#part-ref(<co4-u6-sec-adjoint>, [Part IX, Chapter 8])), whose infinitesimal action is $(op("ad")_X^* xi)(Y) = -xi([X, Y])$. For $lambda in frak(g)^*$, the *coadjoint orbit* $cal(O)_lambda := op("Ad")_G^*(lambda) subset.eq frak(g)^*$ is a homogeneous space $G / G_lambda$ whose tangent space at $xi in cal(O)_lambda$ is $T_xi cal(O)_lambda = { op("ad")_X^* xi : X in frak(g) }$.

#theorem("Kirillov\u{2013}Kostant\u{2013}Souriau (KKS) symplectic form")[
  For every coadjoint orbit $cal(O)_lambda subset.eq frak(g)^*$, the bilinear form
  $
    omega_xi^("KKS")(op("ad")_X^* xi, op("ad")_Y^* xi) := xi([X, Y]) quad (xi in cal(O)_lambda, X, Y in frak(g))
  $
  is well-defined, nondegenerate, closed, and $G$-invariant, making $(cal(O)_lambda, omega^("KKS"))$ a homogeneous Hamiltonian $G$-manifold whose equivariant moment map (#part-ref(<dg-extE-sec-reduction>, [Part IX, Extended Note 5])) is the inclusion $cal(O)_lambda arrow.r.hook frak(g)^*$.
] <p9-bvq-thm-kks>

#proof[
  *Well-definedness and nondegeneracy:* If $op("ad")_X^* xi = 0$, then $xi([X, Y]) = -(op("ad")_X^* xi)(Y) = 0$ for all $Y in frak(g)$ (and by skew-symmetry similarly in $Y$), so $omega_xi^("KKS")$ depends only on the tangent vectors $op("ad")_X^* xi, op("ad")_Y^* xi$. Conversely, if $omega_xi^("KKS")(op("ad")_X^* xi, op("ad")_Y^* xi) = 0$ for all $Y in frak(g)$, then $(op("ad")_X^* xi)(Y) = 0$ for all $Y$, so $op("ad")_X^* xi = 0$.

  *$G$-invariance and moment map:* Since $(op("Ad")_g^*)_*(op("ad")_X^* xi) = op("ad")_(op("Ad")_g X)^*(op("Ad")_g^* xi)$, we have $omega_(op("Ad")_g^* xi)^("KKS")(op("ad")_(op("Ad")_g X)^*(op("Ad")_g^* xi), op("ad")_(op("Ad")_g Y)^*(op("Ad")_g^* xi)) = (op("Ad")_g^* xi)([op("Ad")_g X, op("Ad")_g Y]) = xi([X, Y])$. For $H_X(xi) := xi(X)$ and fundamental vector field $X^(hash)(xi) := op("ad")_X^* xi$, we have $dif H_X(Y^(hash)) = (op("ad")_Y^* xi)(X) = -xi([Y, X]) = xi([X, Y]) = omega_xi^("KKS")(X^(hash), Y^(hash))$, so $i_(X^(hash)) omega^("KKS") = dif H_X$.

  *Closedness:* Observe that $[X^(hash), Y^(hash)](H_W)(xi) = X^(hash)(-H_([Y, W])) - Y^(hash)(-H_([X, W])) = xi([X, [Y, W]] - [Y, [X, W]]) = xi([[X, Y], W]) = -[X, Y]^(hash)(H_W)(xi)$, so $[X^(hash), Y^(hash)] = -[X, Y]^(hash)$. Evaluating Cartan's exterior derivative formula on three fundamental vector fields gives
  $
    (dif omega^("KKS"))_xi(X^(hash), Y^(hash), Z^(hash)) &= X^(hash)(H_([Y, Z])) - Y^(hash)(H_([X, Z])) + Z^(hash)(H_([X, Y])) \
    &quad - omega_xi^("KKS")([X^(hash), Y^(hash)], Z^(hash)) + omega_xi^("KKS")([X^(hash), Z^(hash)], Y^(hash)) - omega_xi^("KKS")([Y^(hash), Z^(hash)], X^(hash)) \
    &= -2 xi([X, [Y, Z]] + [Y, [Z, X]] + [Z, [X, Y]]) = 0
  $
  by the Jacobi identity in $frak(g)$. Since fundamental vector fields span $T_xi cal(O)_lambda$, $dif omega^("KKS") = 0$.
]

#theorem("Kirillov orbit method (nilpotent and compact regimes)")[
  + *Nilpotent Lie groups (Kirillov, 1962):* If $G$ is connected, simply connected, and nilpotent, every coadjoint orbit $cal(O)_lambda subset.eq frak(g)^*$ is symplectomorphic to $RR^(2 k)$ (admitting real Vergne polarizations), and geometric quantization at $planck = 1$ (with Lie algebra action $dif pi_lambda(X) = i Q(H_X)$ matching @p9-bvq-prop-ks-rep) induces a canonical bijection $hat(G) tilde.equiv frak(g)^* / op("Ad")_G^*$ between equivalence classes of irreducible unitary representations and coadjoint orbits, with distributional character $op("Tr") pi_lambda(exp X) = (2 pi)^(-k) integral_(cal(O)_lambda) e^(i chevron.l xi, X chevron.r) (omega^("KKS"))^k / k!$.
  + *Compact semisimple Lie groups (Borel--Weil):* Let $K$ be compact, connected, and simply connected with maximal torus $T$ and a fixed choice of positive roots. A coadjoint orbit $cal(O)_lambda$ through a regular dominant weight $lambda in i frak(t)^* subset.eq frak(k)^*$ (so $cal(O)_lambda tilde.equiv K / T$) satisfies the Weil integrality condition $[omega^("KKS") / (2 pi)] in H^2(cal(O)_lambda; ZZ)$ if and only if $lambda$ is an integral weight. Endowing $cal(O)_lambda tilde.equiv K^CC / B^-$ (where $B^-$ is the opposite Borel subgroup generated by negative roots) with its $K$-invariant K#("\u{00E4}")hler polarization, the space of holomorphic sections $H^0(cal(O)_lambda, L_lambda)$ realizes the irreducible unitary representation $V_lambda$ of $K$ of highest weight $lambda$.
] <p9-bvq-thm-kirillov>

#proof-sketch[
  For nilpotent $G$, Kirillov constructs a *subordinate subalgebra* $frak(h) subset.eq frak(g)$ of maximal dimension (so $lambda([frak(h), frak(h)]) = 0$ and $dim(frak(g) / frak(h)) = frac(1, 2) dim cal(O)_lambda$, defining a real $G$-invariant polarization of $cal(O)_lambda$), forms the $1$-dimensional unitary character $chi_lambda(exp Y) := e^(i lambda(Y))$ on $H = exp(frak(h))$ (matching $dif pi_lambda(Y) = i Q(H_Y)$ at $planck = 1$), and applies Mackey induction $pi_lambda := op("Ind")_H^G chi_lambda$; induction on $dim G$ proves irreducibility, independence of $frak(h)$, and surjectivity onto $hat(G)$. For compact $K$, the flag manifold $K / T tilde.equiv K^CC / B^-$ is projective K#("\u{00E4}")hler; a regular dominant integral weight $lambda$ extends to a holomorphic character of the opposite Borel subgroup $B^-$ defining an ample $K$-equivariant line bundle $L_lambda := K^CC times_(B^-) CC_lambda$ whose Chern connection has curvature $F_nabla = -i omega^("KKS")$ (hence $c_1(L_lambda) = +[omega^("KKS") / (2 pi)] > 0$), and the Borel--Weil theorem (invoking Peter--Weyl decomposition and highest-weight uniqueness from #part-ref(<p5-note-lie-reps>, [Part IX, Extended Note 6])) identifies $H^0(K^CC / B^-, L_lambda)$ with the unique irreducible $K$-module $V_lambda$ of highest weight $lambda$.
]

#example("Coadjoint orbits of SU(2) and spin representations")[
  Take the basis $e_k = -(i / 2) sigma_k$ ($k = 1, 2, 3$) of $frak(s u)(2)$ with $[e_1, e_2] = e_3$ cyclically, and identify $frak(s u)(2)^* tilde.equiv RR^3$ via dual coordinates $xi = sum_(k = 1)^3 x_k e^k$. The coadjoint orbits are the origin ${0}$ (radius $r = 0$, quantizing to the trivial $1$-dimensional spin-$0$ representation) and the concentric spheres $S_r^2 = { xi in RR^3 : ||xi||_2 = r }$ ($r > 0$). At the north pole $xi = r e^3$, $op("ad")_(e_1)^* xi = -r partial_(x_2)$ and $op("ad")_(e_2)^* xi = r partial_(x_1)$, so $omega_(r e^3)^("KKS")(r partial_(x_1), -r partial_(x_2)) = r e^3([e_2, e_1]) = -r$, giving $omega^("KKS") = r^(-1) dif op("Area")_(S_r^2) = r dif Omega_(S^2)$ (where $dif op("Area")_(S_r^2)$ is the induced ambient Euclidean area form on $S_r^2$ and $dif Omega_(S^2)$ is the pullback of the unit-sphere area form along radial projection $xi |-> xi / r$), with total symplectic area $integral_(S_r^2) omega^("KKS") = 4 pi r$. At $planck = 1$, the Weil integrality condition (@p9-bvq-thm-weil) reads
  $
    frac(1, 2 pi) integral_(S_r^2) omega^("KKS") = 2 r in ZZ_(> 0) quad <==> quad r = j in { frac(1, 2), 1, frac(3, 2), 2, dots }.
  $
  With the compatible complex structure on $S_j^2 tilde.equiv CC P^1$ and $F_nabla = -i omega^("KKS")$, we have $c_1(L_j) = +[omega^("KKS") / (2 pi)] = 2 j$, so the prequantum bundle is the ample line bundle $L_j tilde.equiv cal(O)(2 j)$, whose holomorphic sections $H^0(CC P^1, cal(O)(2 j))$ are homogeneous polynomials of degree $2 j$ in two variables---precisely the $(2 j + 1)$-dimensional spin-$j$ representation of $op("SU")(2)$ (#part-ref(<co4-u6-sec-su2>, [Part IX, Chapter 8])). Under the metaplectic half-form correction $K_(CC P^1)^(1 / 2) = cal(O)(-1)$, twisting at a fixed orbit $S_j^2$ gives $L_j times.o cal(O)(-1) tilde.equiv cal(O)(2 j - 1)$ (spin $j - frac(1, 2)$); equivalently, recovering the spin-$j$ module $H^0(CC P^1, cal(O)(2 j))$ with half-forms shifts the quantized orbit radius upward to $r = j + frac(1, 2)$, matching the Weyl half-sum of positive roots $rho = frac(1, 2)$.
] <p9-bvq-ex-su2-orbit>

#key-idea[
  All four quantization frameworks are facets of a single geometric--homological dictionary: a classical field theory is a cyclic $L_infinity$-algebra encoded by a degree-$0$ action solving the BV Classical Master Equation $(S, S) = 0$; integrating out fluctuations via the Homotopy Transfer Theorem generates tree-level Feynman diagrams; applying BV perturbation theory to the Poisson sigma model yields Kontsevich's $L_infinity$-formality morphism classifying formal deformation quantizations; and whenever a symplectic manifold satisfies Weil integrality $[omega / (2 pi)] in H^2(M; ZZ)$ and admits a polarization with metaplectic structure, geometric quantization constructs the non-perturbative quantum Hilbert space---realizing representation theory directly on coadjoint orbits.
] <p9-bvq-key-synthesis>

#reference-note[
  The BV formalism and Schwarz's theorem follow A. Schwarz, "Geometry of Batalin--Vilkovisky quantization," *Comm. Math. Phys.* 155 (1993), M. Henneaux and C. Teitelboim, *Quantization of Gauge Systems* (Princeton, 1992), and K. Costello and O. Gwilliam, *Factorization Algebras in Quantum Field Theory* (Cambridge, 2017/2021). Homotopy algebras and the Homotopy Transfer Theorem follow J.-L. Loday and B. Vallette, *Algebraic Operads* (Springer, 2012), and T. Lada and M. Markl, "Strongly homotopy Lie algebras," *Comm. Algebra* 23 (1995). Weyl quantization follows M. Zworski, *Semiclassical Analysis* (AMS, 2012); deformation quantization and formality follow M. Kontsevich, "Deformation quantization of Poisson manifolds," *Lett. Math. Phys.* 66 (2003), and A. S. Cattaneo and G. Felder, *Comm. Math. Phys.* 212 (2000). Geometric quantization and the orbit method follow N. M. J. Woodhouse, *Geometric Quantization* (Oxford, 1992), B. Kostant, *Quantization and Unitary Representations* (Springer LNM 170, 1970), and A. A. Kirillov, *Lectures on the Orbit Method* (AMS, 2004).
] <p9-bvq-ref-note>

== Exercises <p9-bvq-sec-exercises>

#exercise("BV\u{2013}BRST cohomology for a rotationally invariant quadratic action")[
  Let $G = op("SO")(2)$ act by rotations on $M = RR^2$ with generator $rho = -y partial_x + x partial_y$ and invariant action $S_0(x, y) = frac(1, 2)(x^2 + y^2)$. Construct the minimal BV action $S_("BV")$ on $T^*[-1](RR^2 times RR[1])$ using @p9-bvq-prop-bv-brst, verify directly that $(S_("BV"), S_("BV")) = 0$ and $Delta S_("BV") = 0$ (so $S_("BV")$ also solves the QME), and compute the BV--BRST differential $s_(S_("BV"))$ on every coordinate $x, y, c, x^+, y^+, c^+$.
] <p9-bvq-exer-bv-so2>

#exercise("Chevalley\u{2013}Eilenberg differential as a dual L-infinity coderivation")[
  Let $(frak(g), [dot.c, dot.c])$ be a finite-dimensional Lie algebra concentrated in degree $0$, viewed as an $L_infinity$-algebra with only $ell_2 = [dot.c, dot.c]$ nonzero. Under the dual pairing $alpha(s X_1 dot.o dots dot.o s X_k) := alpha(X_1, dots, X_k)$ (extending $D^*$ by $0$ in degree $0$ for the reduced coalgebra $overline(S)^c(frak(g)[1])$), compute the dual derivation $D^* : Lambda^k frak(g)^* -> Lambda^(k + 1) frak(g)^*$ of the degree-$+1$ coderivation $D = hat(b)_2$, show that it coincides with the Chevalley--Eilenberg differential $(d_("CE") alpha)(X_0, dots, X_k) = sum_(i < j) (-1)^(i + j) alpha([X_i, X_j], X_0, dots, hat(X)_i, dots, hat(X)_j, dots, X_k)$, and verify directly that $(D^*)^2 = 0$ is equivalent to the Jacobi identity.
] <p9-bvq-exer-linf-ce>

#exercise("Moyal star product of quadratic polynomials and sp(2n, R)")[
  For any two quadratic polynomials $f, g$ on $RR^(2 n)$, compute $f star_(planck) g$ explicitly from @p9-bvq-thm-moyal. Prove that the Moyal commutator $(i planck)^(-1)(f star_(planck) g - g star_(planck) f)$ equals the classical Poisson bracket ${f, g}$ *exactly* (with all $O(planck^2)$ terms vanishing), and identify the resulting Lie algebra of homogeneous quadratic polynomials with the symplectic Lie algebra $frak(s p)(2 n, RR)$.
] <p9-bvq-exer-moyal-quad>

#exercise("Coadjoint orbits and KKS quantization of the Heisenberg group")[
  Let $frak(h)_3 = op("span"){X, Y, Z}$ be the $3$-dimensional Heisenberg Lie algebra with $[X, Y] = Z$ and all other brackets zero, and let $H_3$ be the corresponding simply connected Lie group. Classify all coadjoint orbits $cal(O)_lambda subset.eq frak(h)_3^*$: show that the orbits consist of single points in the plane ${ xi(Z) = 0 }$ and affine $2$-planes $P_a := { xi in frak(h)_3^* : xi(Z) = a }$ for $a in RR without {0}$. Compute $omega^("KKS")$ on $P_a$ in dual coordinates $(x^*, y^*)$, verify that it is a constant symplectic form proportional to $a^(-1) dif x^* and dif y^*$, and identify the Kirillov quantization of $P_a$ at $planck = 1$ (with $dif pi(W) = i Q(H_W)$) with the Schr#("\u{00F6}")dinger representation of central character $e^(i a t)$.
] <p9-bvq-exer-kks-heisenberg>

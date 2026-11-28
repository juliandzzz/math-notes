#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Von Neumann Factors, Tomita--Takesaki Modular Theory, and Open Quantum Systems <p6-note-modular-qinfo>

The earlier note on operator algebras (#part-ref(<co4-xg-sec-von-neumann>, [Part VI, Extended Note on operator algebras and Fock spaces])) introduced $C^*$-algebras, the GNS construction, von Neumann algebras $cal(M) = cal(M)''$, and Fock spaces. Modern theoretical physics---spanning algebraic quantum field theory (AQFT), black-hole entanglement entropy, and open quantum many-body dynamics---relies on the *Murray--von Neumann factor classification*, *Tomita--Takesaki modular theory*, and the analysis of *completely positive quantum channels and quantum relative entropy*.

== Murray--von Neumann Factors and Tomita--Takesaki Modular Theory <p6-mq-sec-modular>

A von Neumann algebra $cal(M) subset.eq cal(B)(cal(H))$ is a *factor* if its center is trivial: $cal(M) inter cal(M)' = CC dot.c I$. For arbitrary projections $p, q in cal(M)$, *Murray--von Neumann equivalence* ($p tilde.op q$) means $p = v^* v$ and $q = v v^*$ for some partial isometry $v in cal(M)$. A projection $p$ is *finite* if every projection $q <= p$ with $q tilde.op p$ satisfies $q = p$. This divides all factors into three structural types:
- *Type I* ($"I"_n$ or $"I"_infinity$): possesses a minimal nonzero projection; isomorphic to $cal(B)(cal(H)_0)$ (standard quantum mechanics with tensor-product Hilbert spaces and well-defined density matrices).
- *Type II* ($"II"_1$ or $"II"_infinity$): has no minimal projections, yet possesses nonzero finite projections; a $"II"_1$ factor carries a unique faithful normal *trace* $tau : cal(M) -> CC$ with $tau(I) = 1$ (arising in infinite-temperature spin chains and, remarkably, in recent gravitational crossed-product algebras of de Sitter / black-hole horizons).
- *Type III* ($"III"_lambda$, $lambda in [0, 1]$): every nonzero projection is infinite. In a sigma-finite Type III factor, every nonzero projection is moreover equivalent to $I$. There is no nonzero normal semifinite trace and hence no intrinsic density-matrix representation with respect to such a trace. A vector state on a concrete representation can still be represented by a rank-one density matrix on the ambient $cal(B)(cal(H))$.

Local observable algebras in many standard relativistic QFT models are Type $"III"_1$ under additional hypotheses. Although there need not be an intrinsic reduced density matrix for a spatial region, Araki relative entropy of normal states takes values in $[0, infinity]$: it can be infinite, for instance for states supported on orthogonal projections.

Even without a trace, each faithful normal state determines a modular automorphism group via its GNS representation. In this note inner products are linear in the second variable, including in vector-state formulas.

#definition("Cyclic and separating vector, Tomita operator, and modular group")[
  Let $cal(M) subset.eq cal(B)(cal(H))$ be a von Neumann algebra. A unit vector $Omega in cal(H)$ is *cyclic* for $cal(M)$ if $overline(cal(M) Omega) = cal(H)$ and *separating* for $cal(M)$ if $A Omega = 0 => A = 0$ for $A in cal(M)$ (equivalently, $Omega$ is cyclic for the commutant $cal(M)'$). In QFT, cyclicity of the vacuum for a spacelike complementary region, when provided by the Reeh--Schlieder theorem, gives separation by locality. Now assume that $Omega$ is both cyclic and separating. Define the densely defined *antilinear Tomita operator* $S_0 : cal(M) Omega -> cal(M) Omega$ by
  $
    S_0 (A Omega) := A^* Omega quad (A in cal(M)).
  $
  The closure $S := overline(S_0)$ admits a polar decomposition $S = J Delta^(1 / 2)$, where $Delta := S^* S >= 0$ is the positive self-adjoint *modular operator* and $J$ is the antiunitary *modular conjugation* ($J^2 = I$, $J Delta J = Delta^(-1)$).
] <p6-mq-def-tomita>

#theorem("Tomita\u{2013}Takesaki theorem and KMS thermal equilibrium")[
  For every von Neumann algebra $cal(M)$ with cyclic and separating vector $Omega$:
  + $J cal(M) J = cal(M)'$ (conjugating by $J$ swaps the algebra with its commutant), and
  + $Delta^(i t) cal(M) Delta^(-i t) = cal(M)$ for all $t in RR$, defining the one-parameter *modular automorphism group* $sigma_t^Omega(A) := Delta^(i t) A Delta^(-i t)$.
  + *(KMS condition)* The state $omega(A) := chevron.l Omega, A Omega chevron.r$ satisfies the *Kubo--Martin--Schwinger* thermal equilibrium identity at inverse temperature $beta = 1$: for all $A, B in cal(M)$, $F(t) := omega(A sigma_t^Omega(B))$ extends to a bounded continuous function on the closed strip $-1 <= "Im"(z) <= 0$, analytic in the interior, with boundary value $F(t - i) = omega(sigma_t^Omega(B) A)$.
] <p6-mq-thm-tomita-takesaki>

#proof-sketch[
  The general theorem is cited from Takesaki [Vol. II, Ch. VI]. Here is the complete matrix-algebra calculation. Let $cal(M) = M_n(CC) times.o I_n$ act on $cal(H) = CC^n times.o CC^n tilde.equiv M_n(CC)$ with Hilbert--Schmidt inner product $chevron.l X, Y chevron.r = "Tr"(X^* Y)$, and let $Omega = rho^(1 / 2)$ for an invertible positive density matrix $rho in M_n(CC)$ ($"Tr"(rho) = 1$). Then $cal(M)$ acts by left multiplication $A |-> L_A$, $cal(M)'$ acts by right multiplication $B |-> R_B$, and $Omega = rho^(1 / 2)$ is cyclic and separating.

  For any $X in M_n(CC)$, setting $A = X rho^(-1 / 2)$ gives $S(X) = S(A rho^(1 / 2)) = A^* rho^(1 / 2) = rho^(-1 / 2) X^* rho^(1 / 2)$. Computing the antilinear adjoint via $chevron.l S^* Y, X chevron.r = chevron.l S X, Y chevron.r = "Tr"((rho^(-1 / 2) X^* rho^(1 / 2))^* Y) = "Tr"(rho^(1 / 2) X rho^(-1 / 2) Y) = "Tr"(X rho^(-1 / 2) Y rho^(1 / 2))$ yields $S^*(Y) = rho^(1 / 2) Y^* rho^(-1 / 2)$. Therefore
  $
    Delta(X) = S^* S(X) = rho X rho^(-1), quad J(X) = Delta^(-1 / 2) S(X) = X^*.
  $
  Immediately, $J L_A J(X) = (A X^*)^* = X A^* = R_(A^*)(X) in cal(M)'$, proving $J cal(M) J = cal(M)'$. Also $Delta^(i t) L_A Delta^(-i t)(X) = rho^(i t) A rho^(-i t) X = L_(rho^(i t) A rho^(-i t))(X)$, proving $sigma_t^Omega(A) = rho^(i t) A rho^(-i t) in cal(M)$. Finally, $F(z) := "Tr"(rho A rho^(i z) B rho^(-i z))$ is entire and bounded on the stated strip: the factors $rho^(plus.minus i z)$ have norms bounded independently of $"Re"(z)$ since $rho^(plus.minus i "Re"(z))$ are unitary. By cyclicity of trace, $F(t - i) = "Tr"(rho A rho^(i t + 1) B rho^(-i t - 1)) = "Tr"(rho^(i t) B rho^(-i t) rho A) = omega(sigma_t^Omega(B) A)$.
]

For relativistic QFTs to which the *Bisognano--Wichmann theorem* applies, the modular group $sigma_t^Omega$ of the Minkowski vacuum on the Rindler wedge algebra $cal(A)(W_R)$ is implemented by Lorentz boosts. This yields the Unruh temperature $T = a / (2 pi)$ for proper acceleration $a$ in natural units.

== Open Quantum Systems: CPTP Channels, Kraus, Stinespring, and Lindblad <p6-mq-sec-open-quantum>

In finite-dimensional Hilbert space $cal(H) = CC^d$, a *mixed quantum state* (density operator) is a positive semidefinite matrix $rho >= 0$ with $"Tr"(rho) = 1$. Physical evolutions must remain positive even when acting on half of an entangled state.

#definition("Completely positive trace-preserving (CPTP) map / quantum channel")[
  A linear map $cal(E) : M_d(CC) -> M_(d')(CC)$ is *completely positive* if $cal(E) times.o id_k : M_d(CC) times.o M_k(CC) -> M_(d')(CC) times.o M_k(CC)$ maps positive semidefinite matrices to positive semidefinite matrices for *every* $k >= 1$. It is a *quantum channel* (CPTP map) if it is completely positive and *trace-preserving*: $"Tr"(cal(E)(X)) = "Tr"(X)$ for all $X$.
] <p6-mq-def-cptp>

#theorem("Choi\u{2013}Kraus and Stinespring representation theorems")[
  For a linear map $cal(E) : M_d(CC) -> M_(d')(CC)$, the following are equivalent:
  + $cal(E)$ is a quantum channel (CPTP).
  + *(Choi positivity)* The *Choi matrix* $J(cal(E)) := sum_(i, j = 1)^d cal(E)(|i chevron.r chevron.l j|) times.o |i chevron.r chevron.l j| in M_(d')(CC) times.o M_d(CC)$ is positive semidefinite, and $"Tr"_1(J(cal(E))) = I_d$.
  + *(Kraus representation)* There exist at most $d d'$ operators $K_alpha in CC^(d' times d)$ such that $cal(E)(X) = sum_alpha K_alpha X K_alpha^*$ and $sum_alpha K_alpha^* K_alpha = I_d$.
  + *(Stinespring dilation)* There exist an environment Hilbert space $cal(H)_E$ and an isometry $V : CC^d -> CC^(d') times.o cal(H)_E$ ($V^* V = I_d$) such that $cal(E)(X) = "Tr"_E(V X V^*)$.
] <p6-mq-thm-choi-kraus>

#proof[
  *(1 $=>$ 2).* The unnormalized maximally entangled vector $|Omega_d chevron.r := sum_(i=1)^d |i chevron.r times.o |i chevron.r$ gives a positive rank-$1$ matrix $|Omega_d chevron.r chevron.l Omega_d| = sum_(i, j) |i chevron.r chevron.l j| times.o |i chevron.r chevron.l j|$, and $J(cal(E)) = (cal(E) times.o id_d)(|Omega_d chevron.r chevron.l Omega_d|) >= 0$ by complete positivity. Trace preservation gives $("Tr"_1 J(cal(E)))_(i j) = "Tr"(cal(E)(|i chevron.r chevron.l j|)) = "Tr"(|i chevron.r chevron.l j|) = delta_(i j)$.

  *(2 $=>$ 3).* Diagonalize the positive semidefinite Choi matrix as $J(cal(E)) = sum_alpha |v_alpha chevron.r chevron.l v_alpha|$ (at most $d d'$ nonzero terms). Unvectorize each $|v_alpha chevron.r = sum_(j=1)^d (K_alpha |j chevron.r) times.o |j chevron.r$ into a $d' times d$ matrix $K_alpha$. Then
  $
    sum_alpha (K_alpha |i chevron.r chevron.l j| K_alpha^*) times.o |i chevron.r chevron.l j| = sum_alpha |v_alpha chevron.r chevron.l v_alpha| = J(cal(E)),
  $
  Comparing coefficients gives $cal(E)(X) = sum_alpha K_alpha X K_alpha^*$. With this vectorization, $"Tr"_1(J(cal(E))) = (sum_alpha K_alpha^* K_alpha)^T$, since its $(i,j)$ entry is $sum_alpha chevron.l j | K_alpha^* K_alpha | i chevron.r$. Thus the condition $"Tr"_1(J(cal(E))) = I_d$ is equivalent to $sum_alpha K_alpha^* K_alpha = I_d$.

  *(3 $=>$ 4).* Let $cal(H)_E = CC^r$ with orthonormal basis ${|alpha chevron.r}$ ($r$ Kraus operators) and set $V |psi chevron.r := sum_alpha (K_alpha |psi chevron.r) times.o |alpha chevron.r$. Then $V^* V = sum_alpha K_alpha^* K_alpha = I_d$ and $"Tr"_E(V X V^*) = sum_alpha K_alpha X K_alpha^* = cal(E)(X)$.

  *(4 $=>$ 1).* For any $k >= 1$ and $Y >= 0$, $(V times.o I_k) Y (V^* times.o I_k) >= 0$ and the partial trace $"Tr"_E$ preserves positivity and trace, so $cal(E)$ is CPTP.
]

For *continuous-time* Markovian open quantum dynamics---a one-parameter semigroup of CPTP maps $cal(E)_t = e^(t cal(L))$ ($t >= 0$)---the *Gorini--Kossakowski--Sudarshan--Lindblad (GKSL) theorem* proves that every generator $cal(L)$ takes the exact Lindblad form
$
  dot(rho) = cal(L)(rho) = -i [H, rho] + sum_alpha (L_alpha rho L_alpha^* - frac(1, 2) { L_alpha^* L_alpha, rho }),
$
with Hermitian Hamiltonian $H$ and jump operators $L_alpha$ (preserving Hermiticity, trace, and complete positivity for all $t >= 0$).

== Quantum Relative Entropy and Monotonicity <p6-mq-sec-rel-entropy>

Generalizing Part XI's KL divergence (#part-ref(<p11-note-info-geom>, [Part XI, Extended Note 3])) to non-commuting density matrices $rho, sigma$ yields the *Umegaki quantum relative entropy* $D(rho || sigma) := "Tr"(rho (ln rho - ln sigma))$ when $"supp"(rho) subset.eq "supp"(sigma)$, and $+infinity$ otherwise. The *von Neumann entropy* is $S(rho) := -"Tr"(rho ln rho)$. Logarithms are evaluated on the respective supports, with zero-eigenvalue contributions to $"Tr"(rho ln rho)$ set to zero.

#theorem("Klein's inequality and Data Processing (Uhlmann\u{2013}Lindblad monotonicity)")[
  + *(Klein's inequality)* For all density matrices $rho, sigma$, $D(rho || sigma) >= 0$, with equality iff $rho = sigma$.
  + *(Data-Processing Inequality / Strong Subadditivity)* For every quantum channel (CPTP map) $cal(E)$,
    $
      D(cal(E)(rho) || cal(E)(sigma)) <= D(rho || sigma).
    $
    Taking $cal(E) = "Tr"_C$ and $sigma_(A B C) = (I_A / dim cal(H)_A) times.o rho_(B C)$ yields *strong subadditivity* of von Neumann entropy: $S(rho_(A B C)) + S(rho_B) <= S(rho_(A B)) + S(rho_(B C))$.
] <p6-mq-thm-dpi>

#proof[
  *(Klein's inequality).* Write spectral decompositions $rho = sum_i p_i |u_i chevron.r chevron.l u_i|$ and $sigma = sum_j q_j |v_j chevron.r chevron.l v_j|$ and set the doubly stochastic matrix $P_(i j) := |chevron.l u_i | v_j chevron.r|^2$ ($sum_j P_(i j) = sum_i P_(i j) = 1$). Then
  $
    D(rho || sigma) = sum_(i, j) P_(i j) p_i (ln p_i - ln q_j) >= sum_(i, j) P_(i j) (p_i - q_j) = sum_i p_i - sum_j q_j = 0,
  $
  We use the scalar inequality $p ln(p / q) >= p - q$ (with equality iff $p = q$), with the convention that the logarithmic term is zero for $p = 0$ and $+infinity$ for $p > 0 = q$; terms with $P_(i j) = 0$ are omitted. If the support condition fails then $D(rho || sigma) = +infinity$. In the finite case, equality holds iff $p_i = q_j$ whenever $chevron.l u_i | v_j chevron.r != 0$. In that event every $u_i$ belongs to the $p_i$-eigenspace of $sigma$, so $rho = sigma$. The converse follows from the definition.
]

#proof-sketch[
  *(Data processing).* Joint convexity of $D$ follows from Lieb's concavity theorem. Averaging conjugations by the $d_E^2$ discrete Weyl unitaries on the discarded factor $E$ sends $X$ to $"Tr"_E(X) times.o (I_E / d_E)$. By joint convexity and unitary invariance, this average cannot increase $D$. Tensoring both arguments with $I_E / d_E$ leaves $D$ unchanged, so partial trace cannot increase $D$ either. Isometric conjugation also leaves $D$ unchanged, and Stinespring dilation (@p6-mq-thm-choi-kraus) gives the channel result. See Nielsen--Chuang [7, #("\u{00A7}")11.3] and Witten (2018) for the finite-dimensional and Araki settings, respectively.
]

#reference-note[
  Von Neumann factors and Tomita--Takesaki modular theory follow Takesaki, *Theory of Operator Algebras I--II*, and Witten, "APS Medal for Exceptional Achievement in Research: Invited Article on Entanglement Properties of Quantum Field Theory," *Rev. Mod. Phys.* 90 (2018), 045003; CPTP channels, Lindblad, and quantum relative entropy follow Nielsen--Chuang (Chs. 8, 11) and Watrous, *The Theory of Quantum Information*.
]

== Exercises <p6-mq-sec-exercises>

#exercise("Transpose map is positive but not completely positive")[
  Let $T : M_2(CC) -> M_2(CC)$ be the matrix transpose $X |-> X^T$. Show that $T$ preserves positive semidefiniteness, yet its Choi matrix $J(T)$ is the $4 times 4$ swap operator with eigenvalue $-1$, proving $T$ is not $2$-positive. This failure of complete positivity underlies the partial-transpose entanglement test.
] <p6-mq-exer-transpose>

#exercise("Trace preservation of the GKSL Lindblad generator")[
  Verify directly from cyclicity of trace that for any Hermitian $H$ and any operators $L_alpha$, $"Tr"(cal(L)(rho)) = 0$ and $cal(L)(rho)^* = cal(L)(rho)$ whenever $rho^* = rho$.
] <p6-mq-exer-lindblad>

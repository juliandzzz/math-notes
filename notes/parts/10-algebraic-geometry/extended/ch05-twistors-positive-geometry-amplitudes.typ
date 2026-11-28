#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note

= Twistor Geometry, Positive Geometry, and Feynman Integrals <p10-note-twistors-amplitudes>

Modern scattering-amplitude theory reveals that perturbative quantum field theory (#part-ref(<p11-note-qft-rg-super>, [Part XI Extended Note 5])) is governed less by off-shell Feynman-diagram combinatorics than by projective algebraic geometry (#part-ref(<ag-unit-projective>, [Part X, Projective Varieties])), sheaf cohomology (#part-ref(<ag-unit-schemes>, [Part X, Sheaves and Schemes])), total positivity on Grassmannians, and twisted de Rham cohomology (#part-ref(<dg-ch07>, [Part IX Chapter 7])). This note develops four interconnected pillars of that geometry: *spinor-helicity* and BCFW recursion, the *Penrose twistor* and *Ward* correspondences, *positive geometry* and the *Amplituhedron*, and the *iterated-integral, canonical-$epsilon$, and twisted-cohomology* theory of loop Feynman integrals.

== Spinor-Helicity Formalism and On-Shell Recursion <p10-amp-sec-spinor-helicity>

Standard Lorentz-covariant Feynman rules introduce gauge-redundant polarization vectors for massless particles of spin $1$ or $2$, producing thousands of cancelling terms in multi-gluon scattering. Passing to complexified $4$-dimensional Minkowski space and factoring null momenta into Weyl spinors eliminates this redundancy at the outset.

#definition("Spinor-helicity variables and invariant brackets")[
  Identify complexified Minkowski space $CC^(1, 3)$ (signature $(+, -, -, -)$) with $op("Mat")_(2 times 2)(CC)$ via the Pauli matrices $sigma^mu = (I_2, sigma^1, sigma^2, sigma^3)$:
  $ p_(alpha dot(alpha)) := p_mu sigma^mu_(alpha dot(alpha)) = mat(p_0 + p_3, p_1 - i p_2; p_1 + i p_2, p_0 - p_3), $
  so $det(p_(alpha dot(alpha))) = p_0^2 - p_1^2 - p_2^2 - p_3^2 = p^2$. Under the double cover $op("SL")(2, CC) times op("SL")(2, CC) -> op("SO")(4, CC)$ acting by $p |-> L p R^T$, a nonzero momentum $p in CC^(1, 3)$ is *null* ($p^2 = 0$) iff $op("rank")(p_(alpha dot(alpha))) = 1$, hence iff it admits a *bispinor factorization*
  $ p_(alpha dot(alpha)) = lambda_alpha tilde(lambda)_(dot(alpha)) quad (lambda, tilde(lambda) in CC^2 without {0}), $
  unique up to the *little-group* $CC^*$ rescaling $(lambda, tilde(lambda)) |-> (t lambda, t^(-1) tilde(lambda))$ ($t in CC^*$). For null momenta $p_i = lambda_i tilde(lambda)_i$, define the Lorentz-invariant *angle* and *square* brackets via $epsilon^(1 2) = -epsilon^(2 1) = 1$ and $tilde(epsilon)^(dot(1) dot(2)) = -tilde(epsilon)^(dot(2) dot(1)) = 1$:
  $ chevron.l i j chevron.r := epsilon^(alpha beta) lambda_(i, alpha) lambda_(j, beta) = lambda_(i, 1) lambda_(j, 2) - lambda_(i, 2) lambda_(j, 1), quad [i j] := -tilde(epsilon)^(dot(alpha) dot(beta)) tilde(lambda)_(i, dot(alpha)) tilde(lambda)_(j, dot(beta)) = tilde(lambda)_(i, dot(2)) tilde(lambda)_(j, dot(1)) - tilde(lambda)_(i, dot(1)) tilde(lambda)_(j, dot(2)). $
  For real null momenta, $p_(alpha dot(alpha))$ is Hermitian of rank $1$, so in an arbitrary factorization $tilde(lambda)_(dot(alpha)) = c overline(lambda_alpha)$ with $c in RR without {0}$ ($c > 0$ when $p_0 > 0$). Choosing reality-compatible little-group scaling sets $tilde(lambda)_(dot(alpha)) = op("sgn")(p_0) overline(lambda_alpha)$, giving $[j i] = overline(chevron.l i j chevron.r)$ for real future-directed null momenta ($p_0 > 0$).
] <p10-amp-def-spinor-helicity>

#proposition("Fundamental spinor-helicity identities")[
  For null momenta $p_i = lambda_i tilde(lambda)_i$ ($i = 1, dots, n$):
  + *Antisymmetry:* $chevron.l i j chevron.r = -chevron.l j i chevron.r$ and $[i j] = -[j i]$; in particular $chevron.l i i chevron.r = [i i] = 0$.
  + *Mandelstam factorization:* $s_(i j) := (p_i + p_j)^2 = 2 p_i dot.c p_j = chevron.l i j chevron.r [j i]$.
  + *Schouten identities:* For any four spinors $i, j, k, l$,
    $ chevron.l i j chevron.r chevron.l k l chevron.r + chevron.l j k chevron.r chevron.l i l chevron.r + chevron.l k i chevron.r chevron.l j l chevron.r = 0, quad [i j] [k l] + [j k] [i l] + [k i] [j l] = 0. $
  + *Momentum conservation:* $sum_(i = 1)^n p_i = 0$ is equivalent to $sum_(i = 1)^n lambda_(i, alpha) tilde(lambda)_(i, dot(alpha)) = 0$, implying $sum_(i = 1)^n chevron.l a i chevron.r [i b] = 0$ for all reference spinors $a, b$.
] <p10-amp-prop-spinor-identities>

#proof[
  Antisymmetry is immediate from skew-symmetry of $epsilon, tilde(epsilon)$. For Mandelstam factorization, write
  $ (p_i + p_j)_(alpha dot(alpha)) = mat(lambda_(i, 1), lambda_(j, 1); lambda_(i, 2), lambda_(j, 2)) mat(tilde(lambda)_(i, dot(1)), tilde(lambda)_(i, dot(2)); tilde(lambda)_(j, dot(1)), tilde(lambda)_(j, dot(2))), $
  and take determinants: $(p_i + p_j)^2 = (lambda_(i, 1) lambda_(j, 2) - lambda_(i, 2) lambda_(j, 1))(tilde(lambda)_(i, dot(1)) tilde(lambda)_(j, dot(2)) - tilde(lambda)_(i, dot(2)) tilde(lambda)_(j, dot(1))) = chevron.l i j chevron.r [j i]$.
  For Schouten, $lambda_i, lambda_j, lambda_k in CC^2$ are linearly dependent, so expanding the vanishing $3 times 3$ determinant $det mat(lambda_(i, 1), lambda_(i, 2), chevron.l i l chevron.r; lambda_(j, 1), lambda_(j, 2), chevron.l j l chevron.r; lambda_(k, 1), lambda_(k, 2), chevron.l k l chevron.r) = 0$ along the third column gives $chevron.l i l chevron.r chevron.l j k chevron.r - chevron.l j l chevron.r chevron.l i k chevron.r + chevron.l k l chevron.r chevron.l i j chevron.r = 0$, equivalent to the stated angle-bracket identity by antisymmetry; the square-bracket proof is identical. Contracting $sum_i lambda_(i, alpha) tilde(lambda)_(i, dot(alpha)) = 0$ with $epsilon^(beta alpha) lambda_(a, beta)$ and $-tilde(epsilon)^(dot(alpha) dot(beta)) tilde(lambda)_(b, dot(beta))$ yields $sum_i chevron.l a i chevron.r [i b] = 0$.
] <p10-amp-proof-spinor-identities>

A massless particle of helicity $h in 1/2 ZZ$ carries little-group weight $-2 h$: a color-ordered $n$-point Yang--Mills tree amplitude $A_n (1^(h_1), dots, n^(h_n))$ satisfies $A_n (dots, (t_i lambda_i, t_i^(-1) tilde(lambda)_i)^(h_i), dots) = t_i^(-2 h_i) A_n (dots, (lambda_i, tilde(lambda)_i)^(h_i), dots)$. For $n = 3$ complex null momenta with $p_1 + p_2 + p_3 = 0$, every $s_(i j) = p_k^2 = 0$, so kinematics splits into two branches: *holomorphic* ($[i j] = 0$, $tilde(lambda)_1 prop tilde(lambda)_2 prop tilde(lambda)_3$) and *anti-holomorphic* ($chevron.l i j chevron.r = 0$, $lambda_1 prop lambda_2 prop lambda_3$). Little-group scaling and mass dimension $4 - n = 1$ fix each $3$-gluon amplitude up to a coupling/phase constant on its respective branch; fixing the Yang--Mills normalization gives
$ A_3 (1^-, 2^-, 3^+) = (chevron.l 1 2 chevron.r^3) / (chevron.l 2 3 chevron.r chevron.l 3 1 chevron.r) #h(0.6em) ([i j] = 0), quad A_3 (1^+, 2^+, 3^-) = ([1 2]^3) / ([2 3] [3 1]) #h(0.6em) (chevron.l i j chevron.r = 0). $

#theorem("BCFW on-shell recursion relation (Britto--Cachazo--Feng--Witten)")[
  Fix adjacent legs $(1, n)$ of a color-ordered $n$-point tree amplitude $A_n (1, dots, n)$ ($n >= 4$) at generic complex on-shell kinematics (so $P_k^2 != 0$, $2 P_k dot.c q != 0$, the roots $z_k$ below are pairwise distinct and nonzero, and no unshifted channel vanishes), and deform legs $1, n$ by $z in CC$ via the *$[1, n chevron.r$-shift*:
  $ hat(lambda)_1 (z) = lambda_1, #h(0.7em) hat(tilde(lambda))_1 (z) = tilde(lambda)_1 + z tilde(lambda)_n, quad hat(lambda)_n (z) = lambda_n - z lambda_1, #h(0.7em) hat(tilde(lambda))_n (z) = tilde(lambda)_n. $
  If $A_n (z) := A_n (hat(1)(z), 2, dots, n - 1, hat(n)(z))$ satisfies $lim_(z -> infinity) A_n (z) = 0$, then $A_n = A_n (0)$ is determined recursively by lower-point on-shell amplitudes (and extends as a rational identity to all on-shell kinematics):
  $ A_n = sum_(k = 2)^(n - 2) sum_(h in {+, -}) A_(k + 1) (hat(1)(z_k), 2, dots, k, -hat(P)_k^h (z_k)) dot.c 1 / (P_k^2) dot.c A_(n - k + 1) (hat(P)_k^(-h) (z_k), k + 1, dots, hat(n)(z_k)), $
  where $P_k := sum_(i = 1)^k p_i$, $q_(alpha dot(alpha)) := lambda_(1, alpha) tilde(lambda)_(n, dot(alpha))$, $hat(P)_k (z) := P_k + z q$, and $z_k := -P_k^2 / (2 P_k dot.c q)$ is the unique zero of $hat(P)_k (z)^2 = 0$ (with $lambda_(-P) = i lambda_P$, $tilde(lambda)_(-P) = i tilde(lambda)_P$).
] <p10-amp-thm-bcfw>

#proof[
  Both deformed momenta $hat(p)_1 (z) = lambda_1 hat(tilde(lambda))_1 (z)$ and $hat(p)_n (z) = hat(lambda)_n (z) tilde(lambda)_n$ have rank $<= 1$ and hence remain null for all $z in CC$, while total momentum is conserved: $hat(p)_1 (z) + hat(p)_n (z) = lambda_1 (tilde(lambda)_1 + z tilde(lambda)_n) + (lambda_n - z lambda_1) tilde(lambda)_n = p_1 + p_n$. At tree level, away from unshifted channels, $A_n (z)$ is a rational function of $z$ whose finite poles occur only when a planar propagator $hat(P)_k (z)^2$ ($2 <= k <= n - 2$) separating legs $1$ and $n$ vanishes. Since $q^2 = det(lambda_1 tilde(lambda)_n) = 0$, each denominator is linear in $z$:
  $ hat(P)_k (z)^2 = (P_k + z q)^2 = P_k^2 + 2 z (P_k dot.c q) = P_k^2 (1 - z / z_k). $
  By the genericity hypotheses, the roots $z_k = -P_k^2 / (2 P_k dot.c q)$ are distinct and nonzero, giving simple poles; the final identity extends rationally across the excluded codimension-$1$ kinematic locus. By tree-level unitarity (factorization on a single internal propagator), near $z = z_k$,
  $ A_n (z) tilde.op 1 / (hat(P)_k (z)^2) sum_(h in {+, -}) A_L (z_k, h) A_R (z_k, -h) = -(z_k / (P_k^2 (z - z_k))) sum_(h in {+, -}) A_L (z_k, h) A_R (z_k, -h). $
  Applying Cauchy's residue theorem (#part-ref(<cha-c02>, [Part VII Chapter 2])) to the meromorphic $1$-form $A_n (z) (dif z) / z$ on $PP^1 = CC union {infinity}$, the residue at $infinity$ vanishes because $A_n (z) -> 0$, so
  $ A_n (0) = op("Res")_(z = 0) (A_n (z) / z) = -sum_(k = 2)^(n - 2) op("Res")_(z = z_k) (A_n (z) / z) = sum_(k = 2)^(n - 2) 1 / (P_k^2) sum_(h in {+, -}) A_L (z_k, h) A_R (z_k, -h). $
] <p10-amp-proof-bcfw>

#theorem("Parke--Taylor MHV tree amplitude formula")[
  For all $n >= 3$, the color-ordered maximally helicity violating (MHV) tree-level gluon amplitude with helicities $h_a = h_b = -1$ ($a != b$) and $h_j = +1$ for $j in.not {a, b}$ is
  $ A_n (1^(h_1), dots, n^(h_n)) = (chevron.l a b chevron.r^4) / (chevron.l 1 2 chevron.r chevron.l 2 3 chevron.r dots.c chevron.l n 1 chevron.r). $
  Color-ordered tree amplitudes with $0$ or $1$ negative-helicity gluons vanish identically for all $n >= 4$.
] <p10-amp-thm-parke-taylor>

#proof[
  We take as input two standard Yang--Mills facts: (i) the $[i, j chevron.r$-shift satisfies $A_n (z) = O(z^(-1))$ as $z -> infinity$ whenever $(h_i, h_j) = (-, +)$, and (ii) all-plus and single-minus amplitudes vanish for $n >= 4$ (and $A_3 (+, +, +) = 0$). Proceed by induction on $n >= 3$; the base case $n = 3$ is $A_3 (1^-, 2^-, 3^+) = chevron.l 1 2 chevron.r^3 / (chevron.l 2 3 chevron.r chevron.l 3 1 chevron.r) = chevron.l 1 2 chevron.r^4 / (chevron.l 1 2 chevron.r chevron.l 2 3 chevron.r chevron.l 3 1 chevron.r)$.
  For $n >= 4$, by cyclic symmetry assume $a = 1$ and $2 <= b <= n - 2$ (covering every case for $n >= 5$ and the adjacent case for $n = 4$; the lone non-adjacent $n = 4$ configuration $(1^-, 2^+, 3^-, 4^+)$ is verified in @p10-amp-exer-bcfw-4pt). Apply @p10-amp-thm-bcfw with the $[1, n chevron.r$-shift. On each channel $k in {2, dots, n - 2}$, the right factor $A_R (hat(P)_k^(-h), (k + 1)^+, dots, hat(n)^+)$ vanishes if $-h = +$ (all-plus) and vanishes if $-h = -$ whenever $n - k + 1 >= 4$ (single-minus). Thus only $k = n - 2$ with $h = +$ survives. Set $K := hat(P)_(n - 2)(z_*)$ and $Q := -K = p_(n - 1) + hat(p)_n (z_*)$ (with unshifted $P := p_(n - 1) + p_n = -P_(n - 2)$). In all-outgoing conventions, the left factor $A_(n - 1)(hat(1)^-, 2^(h_2), dots, (n - 2)^(h_(n - 2)), Q^+)$ is $(n - 1)$-point MHV (with $h_b = -1$ and $h_j = +1$ for $j != b$) and the right factor $A_3 ((-Q)^-, (n - 1)^+, hat(n)^+)$ is $3$-point anti-MHV. The pole condition $0 = Q^2 = chevron.l (n - 1) hat(n)(z_*) chevron.r [n (n - 1)]$ gives $z_* = chevron.l (n - 1) n chevron.r / chevron.l (n - 1) 1 chevron.r$. By the vector Schouten identity $chevron.l (n - 1) 1 chevron.r lambda_n - chevron.l (n - 1) n chevron.r lambda_1 = chevron.l n 1 chevron.r lambda_(n - 1)$,
  $ hat(lambda)_n (z_*) = lambda_n - z_* lambda_1 = (chevron.l n 1 chevron.r) / (chevron.l (n - 1) 1 chevron.r) lambda_(n - 1). $
  Using the induction hypothesis for $A_(n - 1)$, $P^2 = chevron.l (n - 1) n chevron.r [n (n - 1)]$, and $A_3 ((-Q)^-, (n - 1)^+, hat(n)^+) = [(n - 1) n]^3 / ([n, -Q] [-Q, n - 1]) = -[(n - 1) n]^3 / ([n Q] [Q (n - 1)])$ (since $[n, -Q] = i [n Q]$ and $[-Q, n - 1] = i [Q (n - 1)]$), we obtain
  $ A_n = (chevron.l 1 b chevron.r^4) / (chevron.l 1 2 chevron.r dots.c chevron.l (n - 3) (n - 2) chevron.r) dot.c (-[(n - 1) n]^3) / (chevron.l (n - 2) Q chevron.r [Q (n - 1)] dot.c chevron.l Q 1 chevron.r [n Q] dot.c chevron.l (n - 1) n chevron.r [n (n - 1)]). $
  Evaluating the two spinor chains via $Q = p_(n - 1) + hat(p)_n (z_*)$ and $[(n - 1) (n - 1)] = [n n] = 0$,
  $ chevron.l (n - 2) Q chevron.r [Q (n - 1)] = (chevron.l n 1 chevron.r) / (chevron.l (n - 1) 1 chevron.r) chevron.l (n - 2) (n - 1) chevron.r [n (n - 1)], quad chevron.l Q 1 chevron.r [n Q] = chevron.l 1 (n - 1) chevron.r [(n - 1) n]. $
  In the denominator, $chevron.l 1 (n - 1) chevron.r / chevron.l (n - 1) 1 chevron.r = -1$ cancels the leading minus sign and $[n (n - 1)]^2 [(n - 1) n] = [(n - 1) n]^3$ cancels the numerator, leaving $A_n = chevron.l 1 b chevron.r^4 / (chevron.l 1 2 chevron.r dots.c chevron.l (n - 1) n chevron.r chevron.l n 1 chevron.r)$.
] <p10-amp-proof-parke-taylor>

== Penrose Twistor Correspondence and Anti-Self-Dual Yang--Mills <p10-amp-sec-twistors>

The Parke--Taylor denominator is purely holomorphic in the spinors $lambda_i$. Penrose's twistor program explains why $4$-dimensional massless physics exhibits such holomorphy: conformal geometry in complexified Minkowski space is equivalent to projective algebraic geometry in $CC PP^3$.

#definition("Twistor space, Klein quadric, and the incidence relation")[
  Let $TT tilde.equiv CC^4$ be *twistor space* with coordinates $Z^A = (lambda_alpha, mu^(dot(alpha)))$ ($alpha in {1, 2}$, $dot(alpha) in {dot(1), dot(2)}$), and let $PP TT := PP(TT) tilde.equiv CC PP^3$ be *projective twistor space*. Define *complexified compactified Minkowski space* as the Grassmannian of $2$-planes in $TT$:
  $ MM_CC := op("Gr")(2, TT) = op("Gr")(2, 4) subset.eq PP(and.big^2 TT) tilde.equiv PP^5. $
  In Pl#("\u{00FC}")cker coordinates $X^(A B) = Z_1^A Z_2^B - Z_2^A Z_1^B$ (#part-ref(<ag-unit-projective>, [Part X, Projective Varieties])), $MM_CC$ is cut out as the smooth *Klein quadric*:
  $ Q = {[X^(A B)] in PP^5 : 1/8 epsilon_(A B C D) X^(A B) X^(C D) = X^(1 2) X^(3 4) - X^(1 3) X^(2 4) + X^(1 4) X^(2 3) = 0} quad (epsilon_(1 2 3 4) = 1). $
  Fix the *line at infinity* $I_infinity := {[0, mu^(dot(alpha))]} subset.eq PP TT$. The affine big cell $MM_CC^"aff" := {L in op("Gr")(2, 4) : L inter I_infinity = emptyset} tilde.equiv CC^4$ consists of graphs of linear maps $lambda_alpha |-> mu^(dot(alpha))$; parametrizing each projective line $L_x subset.eq PP TT$ by a $2 times 2$ matrix $x^(alpha dot(alpha))$ defines the *Penrose incidence relation*
  $ mu^(dot(alpha)) = i x^(alpha dot(alpha)) lambda_alpha. $
  Over the flag manifold $FF_(1, 2)(TT) := {(Z, L) in PP TT times MM_CC : Z in L}$, these projections form the *twistor double fibration*:
  $ PP TT arrow.l^(pi_1) FF_(1, 2)(TT) arrow.r^(pi_2) MM_CC. $
] <p10-amp-def-twistor-correspondence>

#proposition("Fundamental geometry of twistor incidence")[
  Under the double fibration of @p10-amp-def-twistor-correspondence:
  + Every spacetime point $x in MM_CC^"aff"$ corresponds to a projective line $L_x = pi_1 (pi_2^(-1)(x)) tilde.equiv CC PP^1 subset.eq PP TT without I_infinity$.
  + Every twistor $Z = [lambda_alpha, mu^(dot(alpha))] in PP TT without I_infinity$ corresponds to a totally null *self-dual $2$-plane* ($alpha$-plane) $alpha_Z := pi_2 (pi_1^(-1)(Z)) inter MM_CC^"aff" subset.eq MM_CC^"aff"$.
  + Two points $x, y in MM_CC^"aff"$ are null-separated, $(x - y)^2 := det(x^(alpha dot(alpha)) - y^(alpha dot(alpha))) = 0$, if and only if their twistor lines $L_x$ and $L_y$ intersect in $PP TT$.
] <p10-amp-prop-incidence>

#proof[
  For fixed $x in MM_CC^"aff"$, $[lambda_1 : lambda_2] |-> [lambda_alpha : i x^(alpha dot(alpha)) lambda_alpha]$ embeds $CC PP^1$ as a line $L_x subset.eq PP TT without I_infinity$. Conversely, given $Z = [lambda, mu]$ with $lambda != 0$ and a base solution $x_0$ of $mu^(dot(alpha)) = i x_0^(alpha dot(alpha)) lambda_alpha$, any $x in alpha_Z$ satisfies $(x - x_0)^(alpha dot(alpha)) lambda_alpha = 0$. This states that each dotted column of $(x - x_0)^(alpha dot(alpha))$ lies in the $1$-dimensional orthogonal complement $lambda^perp = op("span")(lambda^alpha)$ (where $lambda^alpha := epsilon^(alpha beta) lambda_beta$, even when $x = x_0$ and the kernel is $2$-dimensional), so the general solution is
  $ (x - x_0)^(alpha dot(alpha)) = lambda^alpha tilde(eta)^(dot(alpha)) quad (tilde(eta) in CC^2), $
  since $lambda^alpha lambda_alpha = 0$. Hence $alpha_Z$ is an affine $2$-plane whose tangent vectors $v = lambda tilde(eta)$ all satisfy $det(v) = 0$ (totally null) and whose tangent bivector $v_1 and v_2 prop lambda^alpha lambda^beta tilde(epsilon)^(dot(alpha) dot(beta))$ lies in the self-dual summand $and.big_+^2$. Finally, $L_x inter L_y != emptyset$ iff there exists $lambda != 0$ with $(x - y)^(alpha dot(alpha)) lambda_alpha = 0$, which holds iff $det(x - y) = (x - y)^2 = 0$.
] <p10-amp-proof-incidence>

Equipping $TT$ with the $op("SU")(2, 2)$-invariant Hermitian form $Sigma(Z, overline(Z)) := lambda_alpha overline(mu)^(alpha) + mu^(dot(alpha)) overline(lambda)_(dot(alpha))$ of signature $(+, +, -, -)$ partitions $PP TT$ into $PP TT^+ := {Sigma > 0}$, $PP TT^- := {Sigma < 0}$, and the real $5$-manifold $PP NN := {Sigma = 0}$. Lines $L_x subset.eq PP NN$ correspond to real Minkowski space $RR^(1, 3)$, while lines $L_x subset.eq PP TT^+$ correspond to the *future tube* $MM^+ := {x = u - i v : u, v in RR^(1, 3), #h(0.4em) v^2 > 0, #h(0.4em) v_0 > 0}$, where positive-frequency massless fields are holomorphic.

#proposition("Penrose contour integral for zero-rest-mass fields")[
  Let $U subset.eq MM_CC^"aff"$ be open, $hat(U) := pi_1 (pi_2^(-1)(U)) subset.eq PP TT$, and $n = 2 |h| = -2 h in ZZ_(>= 0)$ for helicity $h <= 0$. Suppose $f$ is a holomorphic section of $cal(O)(2 h - 2) = cal(O)(-n - 2)$ on the overlap $V_0 inter V_1$ of a two-set Stein cover of $hat(U)$ (representing $[f] in H^1 (hat(U), cal(O)(2 h - 2))$). For $x in U$, let $gamma_x subset.eq L_x inter V_0 inter V_1$ be a separating #("\u{010C}")ech $1$-cycle (a finite sum of closed loops oriented as the positive boundary of a neighborhood of $L_x without V_1$ separating it from $L_x without V_0$) and define:
  $ psi_(alpha_1 dots.c alpha_n)(x) := 1 / (2 pi i) integral.cont_(gamma_x) lambda_(alpha_1) dots.c lambda_(alpha_n) f(lambda, i x lambda) chevron.l lambda dif lambda chevron.r, $
  where $chevron.l lambda dif lambda chevron.r := epsilon^(alpha beta) lambda_alpha dif lambda_beta$. Then $psi$ depends only on $[f]$ and solves the massless free-field equations on $U$:
  $ square.stroked psi(x) = 0 #h(0.8em) (n = 0), quad epsilon^(alpha alpha_1) partial_(alpha dot(alpha)) psi_(alpha_1 alpha_2 dots.c alpha_n)(x) = 0 #h(0.8em) (n >= 1). $
] <p10-amp-prop-penrose-contour>

#proof[
  The integrand has homogeneity $(-n - 2) + n + 2 = 0$ in $Z = (lambda, mu)$, so it descends to a holomorphic $1$-form on $L_x inter V_0 inter V_1$. Adding a #("\u{010C}")ech coboundary $g_0 - g_1$ ($g_j in cal(O)(-n - 2)(V_j)$) integrates to $0$ because each $g_j$ extends holomorphically to one side of $gamma_x$ in $L_x tilde.equiv CC PP^1$ (Cauchy's theorem, #part-ref(<cha-c02>, [Part VII Chapter 2])). Differentiating under the integral sign via $partial / (partial x^(alpha dot(alpha))) f(lambda, i x lambda) = i lambda_alpha (partial f) / (partial mu^(dot(alpha)))$:
  - For $n >= 1$, contracting with $epsilon^(alpha alpha_1)$ produces $(epsilon^(alpha alpha_1) lambda_alpha lambda_(alpha_1)) = 0$ in the integrand by skew-symmetry.
  - For $n = 0$, the d'Alembertian $square.stroked = 4 det(partial_(alpha dot(alpha))) = 2 epsilon^(alpha beta) tilde(epsilon)^(dot(alpha) dot(beta)) partial_(alpha dot(alpha)) partial_(beta dot(beta))$ (equivalently the half-scaled operator, which shares the same kernel) inserts $(i lambda_alpha)(i lambda_beta) epsilon^(alpha beta) = 0$, so $square.stroked psi = 0$.
] <p10-amp-proof-penrose-contour>

#theorem("Penrose transform and Ward correspondence")[
  Let $U subset.eq MM_CC^"aff"$ be a convex open subset (such as $MM^+$) and $hat(U) = pi_1 (pi_2^(-1)(U)) subset.eq PP TT$ (so $hat(U) = PP TT^+$ for $U = MM^+$).
  + *(Penrose transform)* For every half-integer helicity $h in 1/2 ZZ$, there is a canonical isomorphism
    $ cal(P) : H^1 (hat(U), cal(O)(2 h - 2)) tilde.equiv cal(Z)_h (U), $
    where $cal(Z)_h (U)$ is the space of holomorphic solutions on $U$ to the massless free-field equation of helicity $h$ (wave equation for $h = 0$, undotted left-handed spin-$|h|$ equations for $h < 0$, and dotted right-handed spin-$h$ equations for $h > 0$).
  + *(Ward correspondence)* Gauge-equivalence classes of holomorphic *anti-self-dual (ASD) Yang--Mills connections* ($F^+ = 0$, cf. #part-ref(<p9-note-index-hodge-ym>, [Part IX Extended Note 7])) on a rank-$r$ vector bundle $E -> U$ stand in canonical bijection with isomorphism classes of holomorphic rank-$r$ vector bundles $cal(E) -> hat(U)$ whose restriction $cal(E)|_(L_x)$ is holomorphically trivial for every $x in U$.
] <p10-amp-thm-penrose-ward>

#proof-sketch[
  Both correspondences push cohomology and bundles across the double fibration $hat(U) arrow.l^(pi_1) F_U arrow.r^(pi_2) U$ ($F_U := pi_2^(-1)(U)$), invoking Leray spectral sequences (#part-ref(<p5-note-derived>, [Part V Extended Note 3])) and Birkhoff--Grothendieck splitting on $CC PP^1$.
  + For the Penrose transform, pull back $cal(O)(2 h - 2)$ along $pi_1$ via the relative de Rham resolution along the contractible fibers $alpha_Z inter U$ ($H^q (alpha_Z inter U, CC) = 0$ for $q >= 1$ by convexity of $U$). Pushing forward along $pi_2$ using $H^0 (CC PP^1, cal(O)(k)) = op("Sym")^k (CC^2)$ ($k >= 0$) and Serre duality $H^1 (CC PP^1, cal(O)(-n - 2)) tilde.equiv H^0 (CC PP^1, cal(O)(n))^*$ identifies $H^1 (hat(U), cal(O)(2 h - 2))$ with symmetric spinor solutions: for $h <= 0$ ($n = -2 h$), realized directly by @p10-amp-prop-penrose-contour; for $h > 0$ ($n = 2 h$), applying $n$ dotted derivatives $partial^n f / (partial mu^(dot(alpha)_1) dots.c partial mu^(dot(alpha)_n))$ inside the contour integral lowers homogeneity from $n - 2$ to $-2$ and yields the dotted spinor field $tilde(psi)_(dot(alpha)_1 dots.c dot(alpha)_n)(x)$ directly.
  + For Ward, since tangent bivectors to $alpha$-planes span the self-dual summand $and.big_+^2$, a connection $nabla$ (#part-ref(<dg-ch03>, [Part IX Chapter 3])) has anti-self-dual curvature $F^+ = 0$ iff $F|_(alpha_Z) = 0$ on every $alpha$-plane. Because each $alpha_Z inter U$ is simply connected, parallel transport defines an $r$-dimensional fiber $cal(E)_Z := H^0 (alpha_Z inter U, ker nabla)$ of flat sections, gluing to a holomorphic bundle $cal(E) -> hat(U)$ trivial on each $L_x$ via evaluation at $x$ ($cal(E)_Z tilde.equiv E_x$). Conversely, given $cal(E) -> hat(U)$ trivial on every $L_x$, setting $E_x := H^0 (L_x, cal(E)|_(L_x))$ gives identifications $E_x tilde.equiv cal(E)_Z$ for $Z in L_x$; differentiating the gluing frames along $alpha$-plane vectors $lambda^alpha tilde(eta)^(dot(alpha))$ yields an $op("End")(E)$-valued section $lambda^alpha A_(alpha dot(alpha))(x, lambda)$ of $cal(O)(1)$ along each fiber $L_x tilde.equiv CC PP^1$, which is therefore linear in $lambda$ and descends to a unique ASD connection $A_(alpha dot(alpha))(x)$ on $E -> U$ flat along every $alpha_Z$.
] <p10-amp-proof-penrose-ward>

#remark("Witten's twistor string and MHV curves")[
  After half-Fourier transforming the full amplitude *including the momentum-conservation delta function* $delta^4 (sum_i lambda_i tilde(lambda)_i)$ into $PP TT$, a Parke--Taylor MHV amplitude (@p10-amp-thm-parke-taylor) has degree-$1$ support --- meaning all $n$ marked twistors $Z_1, dots, Z_n$ lie on a common line $L_x subset.eq PP TT$ --- while an $op("N")^k op("MHV")$ tree amplitude localizes on degree-$(k + 1)$ algebraic curves in $PP TT$ (the Roiban--Spradlin--Volovich--Witten formula), inspiring momentum twistors and the Amplituhedron.
] <p10-amp-rem-twistor-string>

== Positive Geometry, the Positive Grassmannian, and the Amplituhedron <p10-amp-sec-positive-geometry>

Tree-level amplitudes and loop integrands of planar gauge theories can be characterized *without* Lagrangians or spacetime locality: they arise as canonical differential forms uniquely determined by the boundary combinatorics of *positive geometries*.

#definition("Positive geometry and canonical logarithmic form (Arkani-Hamed--Bai--Lam)")[
  Let $X$ be an irreducible complex projective variety of dimension $d$ defined over $RR$, and let $X_(>= 0) subset.eq X(RR)$ be a closed semialgebraic subset equal to the closure of its oriented interior $X_(> 0)$. The pair $(X, X_(>= 0))$ is a *$d$-dimensional positive geometry* if there exists a unique nonzero rational $d$-form $Omega(X, X_(>= 0))$ on $X$ --- its *canonical form* --- satisfying:
  + *(Base case $d = 0$)* $X$ is a single point and $Omega(X, X_(>= 0)) = plus.minus 1$ according to orientation.
  + *(Recursive residue axiom, $d >= 1$)* Every boundary component (facet) $(C, C_(>= 0))$ of $(X, X_(>= 0))$ is a $(d - 1)$-dimensional positive geometry; $Omega(X, X_(>= 0))$ has *at most simple (logarithmic) poles* along the Zariski closures of the boundary components and no poles elsewhere on $X$; and on every facet $C$, the Poincar#("\u{00E9}") residue satisfies
    $ op("Res")_C Omega(X, X_(>= 0)) = Omega(C, C_(>= 0)). $
] <p10-amp-def-positive-geometry>

#proposition("Uniqueness and triangulation additivity of canonical forms")[
  Let $(X, X_(>= 0))$ be a $d$-dimensional positive geometry with $X$ smooth (or, on a normal variety $X$, replace $Omega_X^d$ by the reflexive canonical sheaf $omega_X$ and interpret poles divisorially).
  + *(Uniqueness)* If $H^0 (X, Omega_X^d) = 0$ (as for $X = PP^d$ and $X = op("Gr")(k, n)$), at most one rational $d$-form satisfies @p10-amp-def-positive-geometry.
  + *(Triangulation additivity)* If $X_(>= 0) = union.big_(a = 1)^m P_a$ is a subdivision into $d$-dimensional positive geometries $(X, P_a)$ with pairwise disjoint interiors, matching orientations, and compatible oriented boundary subdivisions, then $Omega(X, X_(>= 0)) = sum_(a = 1)^m Omega(X, P_a)$.
] <p10-amp-prop-canonical-uniqueness>

#proof[
  If $Omega_1, Omega_2$ both satisfy the residue axiom, then $op("Res")_C (Omega_1 - Omega_2) = 0$ on every boundary component $C$. Since $Omega_1 - Omega_2$ has at most simple divisorial poles supported on those components, it is globally regular: $Omega_1 - Omega_2 in H^0 (X, Omega_X^d) = 0$. For triangulation additivity, proceed by induction on $d$ and set $Omega := sum_(a = 1)^m Omega(X, P_a)$. Along any algebraic boundary divisor $C$ of $X_(>= 0)$, the pieces $P_a$ meeting $C$ in codimension $1$ contribute an oriented subdivision of $C_(>= 0)$ together with any internal walls lying in $C$ (each separating two adjacent pieces $P_a, P_b$ with opposite induced orientations, whose residues cancel pairwise); by lower-dimensional additivity on $C$, $op("Res")_C Omega = Omega(C, C_(>= 0))$. Along any purely internal divisor $D$, every codimension-$1$ wall $W subset.eq D$ separates two adjacent pieces inducing opposite orientations on $W$, so their residues along $D$ cancel pairwise and $op("Res")_D Omega = 0$. Thus $Omega$ satisfies all axioms of $(X, X_(>= 0))$, hence equals $Omega(X, X_(>= 0))$ by uniqueness.
] <p10-amp-proof-canonical-uniqueness>

#example("Projective simplex and the ABHY associahedron")[
  + *(Projective $d$-simplex)* On $PP^d$ with homogeneous coordinates $X = [x_0 : dots.c : x_d]$, the simplex $Delta_d := {x_i >= 0}$ has canonical form
    $ Omega(PP^d, Delta_d) = (chevron.l X dif^d X chevron.r) / (x_0 x_1 dots.c x_d) = dif log(x_1 / x_0) and dots.c and dif log(x_d / x_0), $
    where $chevron.l X dif^d X chevron.r := sum_(j = 0)^d (-1)^j x_j dif x_0 and dots.c and hat(dif x_j) and dots.c and dif x_d$. In the chart $x_0 = 1$, taking the residue at $x_d = 0$ strips $dif log x_d$ to yield $(-1)^(d - 1) dif log x_1 and dots.c and dif log x_(d - 1) = Omega(PP^(d - 1), Delta_(d - 1))$ with induced boundary orientation. Triangulating any projective polytope $P subset.eq PP^d (RR)$ via @p10-amp-prop-canonical-uniqueness identifies $Omega(PP^d, P)(Y) = (d! integral_(P^*(Y) inter {W dot.c Y = 1}) chevron.l W dif^d W chevron.r) chevron.l Y dif^d Y chevron.r$ with $d!$ times the dual-slice volume of $P^*(Y)$.
  + *(Associahedron $cal(A)_(n - 3)$)* The $(n - 3)$-dimensional *Stasheff associahedron* $cal(A)_(n - 3)$ is a simple convex polytope whose vertices index complete triangulations of a convex $n$-gon (equivalently, planar cubic trees $T$ with $n$ leaves), whose facets index single diagonals $(i, j)$ with $j - i = k$ ($2 <= k <= n - 2$), cutting the $n$-gon into subpolygons of $k + 1$ and $n - k + 1$ vertices so that each facet factors combinatorially as $cal(A)_(k - 2) times cal(A)_(n - k - 2)$ --- mirroring tree-level factorization. In abstract planar kinematic space (without imposing $4$-dimensional Gram constraints), the ABHY realization sets planar variables $X_(i, j) >= 0$ subject to independent positive mesh constants $c_(i j) = X_(i, j) + X_(i + 1, j + 1) - X_(i, j + 1) - X_(i + 1, j) > 0$ for $1 <= i < i + 2 <= j <= n - 1$. Its canonical form sums over planar cubic trees (with wedges and products over the $n - 3$ *internal* edges $e in T$):
    $ Omega(cal(A)_(n - 3)) = sum_T op("sgn")(T) and.big_(e in T_"int") dif log X_e, $
    encoding the planar bi-adjoint $phi^3$ tree amplitude $m_n = sum_T product_(e in T_"int") 1 / X_e$. For $n = 4$, $cal(A)_1$ is the interval $0 <= s <= c$ ($t = c - s >= 0$) with $Omega(cal(A)_1) = dif log(s / t) = (1 / s + 1 / t) dif s$.
] <p10-amp-ex-simplex-associahedron>

#definition("Totally nonnegative Grassmannian and Postnikov plabic graphs")[
  Represent $op("Gr")(k, n)$ by full-rank $k times n$ matrices $C$ modulo $op("GL")(k, CC)$, with Pl#("\u{00FC}")cker coordinates $Delta_I (C) := det(C_I)$ for $I in binom([n], k)$. The *totally nonnegative Grassmannian* is
  $ op("Gr")_(>= 0)(k, n) := {[C] in op("Gr")(k, n)(RR) : Delta_I (C) >= 0 "for all" I in binom([n], k) "up to a global sign"}, $
  with strictly positive interior $op("Gr")_(> 0)(k, n)$. Intersecting with matroid strata (#part-ref(<p12-note-species-matroids>, [Part XII Extended Note 1])) prescribing ${I : Delta_I (C) = 0}$ decomposes $op("Gr")_(>= 0)(k, n)$ into *positroid cells* $S_(cal(M))$. A *plabic (planar bicolored) graph* $G$ is a planar graph in a disk with $n$ degree-$1$ boundary vertices $1, dots, n$ and black/white internal vertices. A *perfect orientation* (black out-degree $1$, white in-degree $1$, $k$ boundary sources $I_0 in binom([n], k)$) with positive edge weights $x_e > 0$ defines the *boundary measurement matrix* $C(G) in op("Mat")_(k times n)(RR)$ having the $k times k$ identity submatrix on source columns $I_0$, and on each sink $j in [n] without I_0$ ($i in I_0$), $C_(i j) = (-1)^(s(i, j)) M_(i j)$, where $s(i, j)$ counts sources in $I_0$ strictly between $i$ and $j$, and $M_(i j) = sum_(P : i -> j) (-1)^(op("wind")(P)) product_(e in P) x_e$ is the winding-signed directed walk sum (rationally resummed when $G$ has directed cycles).
] <p10-amp-def-pos-grassmannian>

#theorem("Postnikov cell parameterization and canonical form of Gr_(>= 0)(k, n)")[
  + *(Postnikov)* Every positroid cell $S_(cal(M)) subset.eq op("Gr")_(>= 0)(k, n)$ is homeomorphic to $RR_(> 0)^d$, and the boundary-measurement map of any *reduced* plabic graph $G$ for $cal(M)$ (with $d + 1$ faces) induces a birational diffeomorphism $RR_(> 0)^d tilde.equiv S_(cal(M))$ in positive face weights $(alpha_1, dots, alpha_d)$. In particular, $op("Gr")_(>= 0)(k, n) = overline(op("Gr")_(> 0)(k, n))$.
  + *(Canonical form)* $(op("Gr")(k, n), op("Gr")_(>= 0)(k, n))$ is a $k(n - k)$-dimensional positive geometry with canonical form
    $ Omega(op("Gr")_(>= 0)(k, n)) = (and.big_(a = 1)^k and.big_(b = 1)^(n - k) dif X_(a b)) / (Delta_(1, 2, dots, k)(C) Delta_(2, 3, dots, k + 1)(C) dots.c Delta_(n, 1, dots, k - 1)(C)) quad ("in gauge-fixed chart" C = (I_k | X)), $
    equivalently obtained upstairs by horizontal contraction modulo $op("GL")(k)$, with the product of the $n$ cyclic consecutive Pl#("\u{00FC}")cker minors in the denominator; in any reduced top-cell plabic face chart on $op("Gr")_(> 0)(k, n)$, it pulls back to $plus.minus and.big_(r = 1)^(k(n - k)) dif log alpha_r$.
] <p10-amp-thm-postnikov-pos-grass>

#proof-sketch[
  Postnikov constructs reduced plabic graphs from *decorated permutations* $pi : [n] -> [n]$ indexing positroid cells via Grassmann necklaces and proves total nonnegativity by a subtraction-free expansion (generalizing Lindstr#("\u{00F6}")m--Gessel--Viennot non-intersecting path determinants) in the face weights $alpha_r > 0$. On any reduced top-cell chart, $Omega(op("Gr")_(>= 0)(k, n))$ pulls back to $plus.minus and.big_r dif log alpha_r$. Along each of the $n$ codimension-$1$ positroid facets $Delta_([i, i + k - 1]) = 0$, passing to a facet-adapted reduced plabic chart (in which the facet is cut out by the vanishing of a single removable edge weight) yields the induced residue $plus.minus and.big_(s != r) dif log alpha_s = Omega(S_(G'))$ with the induced boundary orientation, matching the simple poles of the cyclic-minor form.
] <p10-amp-proof-postnikov-pos-grass>

For $k = 1$, $op("Gr")_(>= 0)(1, n) = Delta_(n - 1)$ recovers the simplex; for $k = 2$, the cyclic denominator $Delta_(1, 2) Delta_(2, 3) dots.c Delta_(n, 1)$ is precisely the Parke--Taylor denominator of @p10-amp-thm-parke-taylor.

#lemma("Well-definedness of the Amplituhedron map via sign variation")[
  Let $k, m >= 1$, $n >= k + m$, and $Z in op("Mat")_(> 0)(n, k + m)$ (all $(k + m) times (k + m)$ minors strictly positive). Then for every $C in op("Gr")_(>= 0)(k, n)$, the matrix $Y := C Z in op("Mat")_(k times (k + m))(RR)$ has full rank $k$.
] <p10-amp-lem-amplituhedron-welldef>

#proof[
  For $v in RR^n without {0}$, let $op("var")(v)$ count sign changes among the nonzero entries of $v$.
  + *Lower bound ($v^T Z = 0 => op("var")(v) >= p := k + m$):* Since every $p$ rows $Z_(i_1), dots, Z_(i_p)$ of $Z$ have positive determinant, $|op("supp")(v)| >= p$. If $op("var")(v) <= p - 1$, grouping $op("supp")(v)$ into maximal constant-sign contiguous blocks and subdividing blocks of size $>= 2$ yields $p$ nonempty contiguous constant-sign subsets $B_1 < dots.c < B_p$ partitioning $op("supp")(v)$. Putting $u_r := sum_(i in B_r) |v_i| Z_i in RR^p$, multilinearity gives $det(u_1, dots, u_p) = sum_(i_r in B_r) |v_(i_1)| dots.c |v_(i_p)| det(Z_(i_1), dots, Z_(i_p)) > 0$, contradicting $0 = v^T Z = sum_(r = 1)^p sigma_r u_r$ ($sigma_r in {plus.minus 1}$).
  + *Upper bound ($v = a^T C != 0 => op("var")(v) <= k - 1$):* First assume $C in op("Gr")_(> 0)(k, n)$. If $op("var")(v) >= k$, pick $i_0 < dots.c < i_k$ where $v_(i_r)$ strictly alternates in sign. Stacking $(v_(i_0), dots, v_(i_k))$ atop $C_(dot.c, {i_0, dots, i_k})$ gives a singular $(k + 1) times (k + 1)$ matrix; expanding along the top row gives $0 = sum_(r = 0)^k (-1)^r v_(i_r) Delta_({i_0, dots, hat(i_r), dots, i_k})(C)$, impossible since every term has the same strict sign. For general $C in op("Gr")_(>= 0)(k, n)$, choose $C_j in op("Gr")_(> 0)(k, n)$ with $C_j -> C$ (@p10-amp-thm-postnikov-pos-grass); $k + 1$ strictly alternating entries in $a^T C$ would persist in $a^T C_j$ for large $j$, contradiction.
  Since $k - 1 < k + m$, no nonzero $a in RR^k$ satisfies $a^T C Z = 0$, so $op("rank")(C Z) = k$.
] <p10-amp-proof-amplituhedron-welldef>

#definition("Tree and loop Amplituhedron (Arkani-Hamed--Trnka)")[
  Fix positive external data $Z in op("Mat")_(> 0)(n, k + m)$ ($m = 4$ corresponds to momentum-twistor kinematics of $op("N")^k op("MHV")$ amplitudes in planar $cal(N) = 4$ super-Yang--Mills).
  + The *tree Amplituhedron* is the image under the projection of @p10-amp-lem-amplituhedron-welldef:
    $ cal(A)_(n, k, m)(Z) := tilde(Z)(op("Gr")_(>= 0)(k, n)) subset.eq op("Gr")(k, k + m), quad tilde(Z)(C) := [C dot.c Z]. $
    For $k = 1$, $cal(A)_(n, 1, m)(Z)$ is a cyclic polytope in $PP^m$; for $k + m = n$, $cal(A)_(n, k, n - k)(Z) tilde.equiv op("Gr")_(>= 0)(k, n)$.
  + For $m = 4$ and loop order $L >= 1$, let $cal(D)_(n, k)^((L))$ be the open extended-positive domain of tuples $(C, D_1, dots, D_L)$ ($C in op("Mat")_(k times n)(RR)$, $D_ell in op("Mat")_(2 times n)(RR)$) such that $C$ and every stacked matrix $mat(C; D_(ell_1); dots.v; D_(ell_r))$ ($k + 2 r <= n$) have full rank $k + 2 r$ and strictly positive maximal minors; then $Y = [C Z] in op("Gr")(k, k + 4)$ and each projected loop row span $cal(L)_ell = [D_ell Z]$ defines a $2$-plane in $RR^(k + 4) slash Y$. The *$L$-loop Amplituhedron* $cal(A)_(n, k, 4)^((L))(Z)$ is the closure of the image of $cal(D)_(n, k)^((L))$ under $(C, D_ell) |-> (Y, cal(L)_1, dots, cal(L)_L)$. Its canonical logarithmic form $Omega(cal(A)_(n, k, 4)^((L)))$ encodes the all-loop planar $cal(N) = 4$ SYM integrand, with momentum-twistor supersymmetric BCFW recursion (extending @p10-amp-thm-bcfw) providing triangulations of $cal(A)_(n, k, 4)(Z)$ by images of $4 k$-dimensional positroid cells.
] <p10-amp-def-amplituhedron>

== Chen Iterated Integrals, Polylogarithms, IBP, and Twisted Cohomology <p10-amp-sec-feynman-integrals>

Integrating loop integrands over loop momenta yields multi-valued transcendental functions of the kinematic invariants. Chen iterated integrals, Goncharov's symbol, Henn's canonical $epsilon$-form differential equations, and twisted intersection theory convert loop integration into finite-dimensional linear algebra.

#definition("Chen iterated integrals and Multiple Polylogarithms (MPLs)")[
  Let $omega_1, dots, omega_w$ be smooth $1$-forms on a manifold $M$ and $gamma : [0, 1] -> M$ a piecewise-smooth path with $gamma^* omega_j = f_j (t) dif t$. The *Chen iterated integral* of *weight* $w$ along $gamma$ is
  $ I_gamma (omega_1, dots, omega_w) := integral_(0 <= t_1 <= t_2 <= dots.c <= t_w <= 1) f_1 (t_1) f_2 (t_2) dots.c f_w (t_w) dif t_1 dots.c dif t_w, quad I_gamma () := 1. $
  On $CC without {a_1, dots, a_w}$ (with chosen branch and path $gamma_(0, z)$ from $0$ to $z$ avoiding the letters), *Goncharov's Multiple Polylogarithms* (MPLs) are defined recursively for $a_1, dots, a_w in CC$ (not all zero) by
  $ G(a_1, dots, a_w; z) := integral_0^z (dif t) / (t - a_1) G(a_2, dots, a_w; t), quad G(; z) := 1, quad G(underbrace(0 comma dots comma 0, w); z) := (log z)^w / w!. $
  With $omega_a := dif log(t - a)$ along $gamma_(0, z)$, $G(a_1, dots, a_w; z) = I_(gamma_(0, z))(omega_(a_w), dots, omega_(a_1))$ when $a_w != 0$; for trailing-zero letters ($a_w = 0$, e.g. $G(1, 0; z) = integral_0^z (log t) / (t - 1) dif t$), the identification uses tangential-basepoint regularization at $0$ (making $G$ finite even where the raw Chen integral diverges). For $|z| < 1$, $op("Li")_w (z) = sum_(m = 1)^infinity z^m / m^w = -G(underbrace(0 comma dots comma 0, w - 1), 1; z)$, extending by analytic continuation to $CC without [1, infinity)$.
] <p10-amp-def-chen-mpl>

#proposition("Shuffle algebra and path-composition identities")[
  Let $op("Sh")(r, s)$ be the set of $(r, s)$-shuffles ($sigma in S_(r + s)$ with $sigma(1) < dots.c < sigma(r)$ and $sigma(r + 1) < dots.c < sigma(r + s)$). Then:
  + *(Shuffle product)* $I_gamma (omega_1, dots, omega_r) dot.c I_gamma (omega_(r + 1), dots, omega_(r + s)) = sum_(sigma in op("Sh")(r, s)) I_gamma (omega_(sigma^(-1)(1)), dots, omega_(sigma^(-1)(r + s)))$. In particular, MPLs form a shuffle algebra: $G(bold(a); z) G(bold(b); z) = sum_(bold(c) in bold(a) sha bold(b)) G(bold(c); z)$.
  + *(Path composition)* For concatenated paths $gamma_1 dot.c gamma_2$, $I_(gamma_1 dot.c gamma_2)(omega_1, dots, omega_w) = sum_(k = 0)^w I_(gamma_1)(omega_1, dots, omega_k) I_(gamma_2)(omega_(k + 1), dots, omega_w)$.
] <p10-amp-prop-shuffle>

#proof[
  By Fubini's theorem, $I_gamma (omega_1, dots, omega_r) I_gamma (omega_(r + 1), dots, omega_(r + s))$ integrates $product_(j = 1)^(r + s) f_j (u_j)$ over $Delta_r times Delta_s = {0 <= u_1 <= dots.c <= u_r <= 1, #h(0.4em) 0 <= u_(r + 1) <= dots.c <= u_(r + s) <= 1}$. Away from the measure-zero hyperplanes $u_i = u_j$, each point determines a unique permutation $tau in S_(r + s)$ with $0 < u_(tau(1)) < dots.c < u_(tau(r + s)) < 1$; the simplex inequalities hold iff $sigma := tau^(-1) in op("Sh")(r, s)$. Substituting $t_m := u_(tau(m)) = u_(sigma^(-1)(m))$ on each open simplex yields the shuffle sum. For path composition, parametrizing $gamma_1$ on $[0, 1]$ and $gamma_2$ on $[1, 2]$ decomposes $0 <= t_1 <= dots.c <= t_w <= 2$ (up to measure zero) into the disjoint union over $k = 0, dots, w$ of ${0 <= t_1 <= dots.c <= t_k <= 1 <= t_(k + 1) <= dots.c <= t_w <= 2}$, whose integrals factor as $I_(gamma_1)(omega_1, dots, omega_k) I_(gamma_2)(omega_(k + 1), dots, omega_w)$.
] <p10-amp-proof-shuffle>

#definition("Goncharov's symbol map")[
  Let $F$ be a pure weight-$w$ iterated integral of $dif log$ forms over an algebraic function field $cal(K)$, with total differential $dif F = sum_i F_i dif log R_i$ ($F_i$ of weight $w - 1$, *symbol letters* $R_i in cal(K)^*$). *Goncharov's symbol* $cal(S)(F) in ((cal(K)^* slash CC^*) times.o_ZZ QQ)^(times.o w)$ is defined recursively by $cal(S)(log R) := [R]$ and
  $ cal(S)(F) := sum_i cal(S)(F_i) times.o [R_i], $
  with the group law in each slot written multiplicatively ($dots.c times.o (R_1 R_2) times.o dots.c = dots.c times.o R_1 times.o dots.c + dots.c times.o R_2 times.o dots.c$, and constants $c in CC^*$ are killed by the quotient $cal(K)^* slash CC^*$). For example, $dif op("Li")_w (z) = op("Li")_(w - 1)(z) dif log z$ and $op("Li")_1 (z) = -log(1 - z)$ give $cal(S)(op("Li")_w (z)) = -(1 - z) times.o z times.o dots.c times.o z$.
] <p10-amp-def-symbol>

#theorem("Integrability condition for symbols")[
  If $T = sum_I c_I R_(i_1) times.o dots.c times.o R_(i_w)$ is the symbol of a homotopy-invariant iterated integral $F$, then for every adjacent pair of slots $(k, k + 1)$ ($1 <= k <= w - 1$),
  $ sum_I c_I (dif log R_(i_k) and dif log R_(i_(k + 1))) R_(i_1) times.o dots.c times.o hat(R_(i_k)) times.o hat(R_(i_(k + 1))) times.o dots.c times.o R_(i_w) = 0 $
  in $Omega^2 (cal(K)) times.o ((cal(K)^* slash CC^*) times.o_ZZ QQ)^(times.o (w - 2))$. Conversely, a tensor satisfying this integrability condition in every adjacent pair integrates locally to a homotopy-invariant Chen iterated integral.
] <p10-amp-thm-symbol-integrability>

#proof-sketch[
  By Chen's reduced bar-complex theorem, homotopy-invariant iterated integrals of closed logarithmic $1$-forms $omega_i := dif log R_i$ correspond to $0$-cocycles $tilde(T) = sum_I c_I [omega_(i_1) | dots.c | omega_(i_w)]$ in the reduced bar complex $B(Omega^(dot.c)(cal(K)))$, whose symbol replaces each $omega_i$ by $[R_i] in (cal(K)^* slash CC^*) times.o_ZZ QQ$. Because every $dif log R_i$ is closed ($dif omega_i = 0$), the internal differential drops out and the bar differential reduces purely to wedging adjacent slots:
  $ dif_B tilde(T) = sum_(k = 1)^(w - 1) (-1)^k sum_I c_I [omega_(i_1) | dots.c | omega_(i_k) and omega_(i_(k + 1)) | dots.c | omega_(i_w)]. $
  Separating terms by the slot $k$ carrying the $2$-form factor, the cocycle condition $dif_B tilde(T) = 0$ is equivalent to the stated integrability relation in every adjacent pair $(k, k + 1)$ (without pushing the $QQ$-linear symbol map through nonconstant $cal(K)$-valued $2$-forms).
] <p10-amp-proof-symbol-integrability>

In dimensional regularization ($D = d_0 - 2 epsilon$), a *complete* scalar $L$-loop *Feynman integral family* is specified by $N$ independent inverse propagators $D_1, dots, D_N$ spanning all scalar products of loop momenta with loop and external momenta (including auxiliary irreducible scalar products with $nu_j <= 0$ generated by differentiation):
$ I(nu; x, epsilon) := integral (product_(ell = 1)^L (dif^D k_ell) / (i pi^(D slash 2))) 1 / (D_1^(nu_1) dots.c D_N^(nu_N)) quad (nu in ZZ^N). $
Because total derivatives vanish in dimensional regularization (rigorously on regulated cycles and by analytic continuation in $D$), every loop momentum $k_a$ and loop or external vector $v^mu$ yields an *Integration-By-Parts (IBP) identity* (Chetyrkin--Tkachov):
$ 0 = integral (product_(ell = 1)^L (dif^D k_ell) / (i pi^(D slash 2))) (partial) / (partial k_a^mu) ( (v^mu) / (D_1^(nu_1) dots.c D_N^(nu_N)) ). $
By the Smirnov--Petukhov finiteness theorem (explained cohomologically below), the $QQ(x, epsilon)$-vector space of a complete family modulo IBP relations has *finite dimension* $M$. A basis $bold(I) = (I_1, dots, I_M)^T$ of *master integrals* satisfies a closed flat Gauss--Manin differential system $dif bold(I)(x, epsilon) = A(x, epsilon) bold(I)(x, epsilon)$ with $dif A - A and A = 0$.

#theorem("Henn's canonical epsilon-form differential equations")[
  Suppose an invertible basis change $bold(J)(x, epsilon) = T(x, epsilon) bold(I)(x, epsilon)$ puts the master-integral system into *canonical $epsilon$-form*:
  $ dif bold(J)(x, epsilon) = epsilon dif tilde(A)(x) bold(J)(x, epsilon), quad dif tilde(A)(x) = sum_(k = 1)^r M_k dif log alpha_k (x), $
  with constant matrices $M_k in op("Mat")_(M times M)(QQ)$ and algebraic letters $alpha_k (x)$ independent of $epsilon$. Then:
  + Flatness holds identically in $epsilon$ iff $dif tilde(A) and dif tilde(A) = 0$.
  + Along any path $gamma$ from $x_0$ to $x$ on a common algebraic cover avoiding both zeros and poles of the letters ($union.big_k {alpha_k = 0, infinity}$), the unique analytic continuation is the path-ordered exponential
    $ bold(J)(x, epsilon) = cal(P) exp(epsilon integral_gamma dif tilde(A)) bold(J)(x_0, epsilon) = (sum_(m = 0)^infinity epsilon^m U^((m))(x)) bold(J)(x_0, epsilon), $
    where $U^((m))(x) := sum_(1 <= i_1, dots, i_m <= r) M_(i_m) dots.c M_(i_1) I_gamma (omega_(i_1), dots, omega_(i_m))$ and $omega_k := dif log alpha_k$. Expanding $bold(J)(x_0, epsilon) = sum_(w >= 0) epsilon^w bold(J)^((w))(x_0)$ gives $bold(J)^((w))(x) = sum_(m = 0)^w U^((m))(x) bold(J)^((w - m))(x_0)$; if the boundary vector has uniform transcendental weight, each $bold(J)^((w))(x)$ has pure weight $w$ (combining length-$m$ iterated integrals with weight-$(w - m)$ boundary constants), and its top weight-$w$ symbol modulo positive-weight constants is read off directly from $U^((w))(x) bold(J)^((0))(x_0)$.
] <p10-amp-thm-henn-canonical>

#proof[
  Substituting $A = epsilon dif tilde(A)$ into $dif A - A and A = 0$ gives $epsilon dif^2 tilde(A) - epsilon^2 dif tilde(A) and dif tilde(A) = 0$; since $dif(dif log alpha_k) = 0$, this holds iff $dif tilde(A) and dif tilde(A) = 0$. Pulling back along $gamma : [0, 1] -> M$ with $gamma^* (dif tilde(A)) = Omega(t) dif t = sum_k M_k f_k (t) dif t$ gives $bold(J)'(t) = epsilon Omega(t) bold(J)(t)$, whose Volterra equation $bold(J)(t) = bold(J)(0) + epsilon integral_0^t Omega(t_1) bold(J)(t_1) dif t_1$ iterates to
  $ bold(J)(t) = sum_(w = 0)^infinity epsilon^w integral_(0 <= t_1 <= dots.c <= t_w <= t) Omega(t_w) dots.c Omega(t_1) dif t_1 dots.c dif t_w bold(J)(0). $
  Boundedness of $Omega(t)$ on $[0, 1]$ and simplex volume $t^w / w!$ ensure absolute and uniform convergence in $t in [0, 1]$ and on every compact subset of $epsilon in CC$; expanding $Omega(t_m) = sum_(i_m) M_(i_m) f_(i_m)(t_m)$ at $t = 1$ yields the stated series. Termwise differentiation verifies $bold(J)'(t) = epsilon Omega(t) bold(J)(t)$, and $dif tilde(A) and dif tilde(A) = 0$ guarantees homotopy invariance.
] <p10-amp-proof-henn-canonical>

The conceptual origin of IBP reduction and master-integral finiteness is *twisted de Rham cohomology* (Aomoto--Kita, Mastrolia--Mizera). In the Baikov or Lee--Pomeransky representation, a Feynman integral becomes a *twisted period* $I(phi) = integral_(cal(C)) u(z) phi(z)$ with multivalued twist $u(z) := product_(j = 1)^m P_j (z)^(gamma_j)$ on the affine complement $X := CC^n without union.big_(j = 1)^m {P_j (z) = 0}$, where $phi in Omega^n (X)$ is algebraic, $gamma_j$ are generic linear functions of $epsilon$, and $cal(C) in H_n (X, cal(L)_u)$ is a twisted (or regularized relative) cycle (#part-ref(<co4-unit-homology>, [Part V Chapter 4])) carrying sections of the rank-$1$ local system $cal(L)_u$ generated by $u$.

#definition("Twisted de Rham cohomology and intersection numbers")[
  Set $omega := dif log u = sum_(j = 1)^m gamma_j dif log P_j in Omega^1 (X)$ and define the *twisted covariant derivative* $nabla_omega := dif + omega and : Omega^k (X) -> Omega^(k + 1)(X)$ (whose horizontal sections are multiples of $u^(-1)$, spanning the dual local system $cal(L)_u^or = cal(L)_(u^(-1))$). Since $dif omega = 0$ and $omega and omega = 0$, $nabla_omega^2 = 0$, defining the *twisted de Rham cohomology* $H^k (X, nabla_omega) := ker nabla_omega slash op("im") nabla_omega$. For any $(n - 1)$-form $xi$, Stokes' theorem gives $integral_(cal(C)) u (nabla_omega xi) = integral_(cal(C)) dif (u xi) = 0$: *IBP identities are literally exactness relations $phi tilde.op phi + nabla_omega xi$ in $H^n (X, nabla_omega)$*.
  Under non-resonance (clean-extension) hypotheses on $gamma_j$ along a simple normal-crossings compactification of $X$, the natural map $H_c^n (X, nabla_omega) -> H^n (X, nabla_omega)$ is an isomorphism; its inverse $iota_c : H^n (X, nabla_omega) tilde.equiv H_c^n (X, nabla_omega)$ defines the *cohomology intersection number* pairing $H^n (X, nabla_omega)$ with $H^n (X, nabla_(-omega))$:
  $ chevron.l phi_L | phi_R chevron.r := 1 / ((2 pi i)^n) integral_X iota_c (phi_L) and phi_R in CC(gamma). $
] <p10-amp-def-twisted-cohomology>

#theorem("Twisted cohomology finiteness and intersection-number IBP projection")[
  Assume the exponents $gamma_j$ are generic (non-resonant on every boundary stratum of a normal-crossings compactification of $X$).
  + *(Aomoto--Kita vanishing and dimension)* $H^k (X, nabla_omega) = 0$ for $k != n$, and
    $ M := dim H^n (X, nabla_omega) = (-1)^n chi(X) = sum_(omega(z) = 0) op("mult")_z (omega) < infinity, $
    equaling the signed Euler characteristic of $X$ and the number of critical points of $log u$ in $X$ counted with multiplicity (or simple zeros when all critical points are nondegenerate).
  + *(Linear-algebraic IBP reduction)* The intersection pairing is nondegenerate. For any bases ${e_1, dots, e_M}$ of $H^n (X, nabla_omega)$ and ${h_1, dots, h_M}$ of $H^n (X, nabla_(-omega))$ with $C_(i j) := chevron.l e_i | h_j chevron.r$, every $phi in H^n (X, nabla_omega)$ projects onto the master basis by
    $ phi = sum_(i, j = 1)^M chevron.l phi | h_j chevron.r (C^(-1))_(j i) e_i. $
] <p10-amp-thm-twisted-intersection>

#proof-sketch[
  By Grothendieck's algebraic de Rham theorem, $H^k (X, nabla_omega) tilde.equiv H^k (X, cal(L)_u^or)$ for the dual rank-$1$ local system $cal(L)_u^or = cal(L)_(u^(-1))$. Artin vanishing on affine $X$ together with Poincar#("\u{00E9}")--Verdier duality ($H_c^k tilde.equiv H^k$ under non-resonance on every stratum of a simple normal-crossings compactification $overline(X)$ with boundary $D = overline(X) without X$) forces $H^k = 0$ for $k != n$, whence $(-1)^n dim H^n (X, nabla_omega) = chi(X)$. Viewing $omega$ as a global section of the logarithmic cotangent bundle $Omega_(overline(X))^1 (log D)$ with non-vanishing residues along $D$, the top logarithmic Chern number $integral_(overline(X)) c_n (Omega_(overline(X))^1 (log D)) = (-1)^n chi(X)$ equals the number of zeros of $omega$ in $X$ counted with multiplicity. Nondegeneracy is Poincar#("\u{00E9}") duality between $H_c^n (X, nabla_omega)$ and $H^n (X, nabla_(-omega))$, and expanding $phi = sum_i c_i e_i$ against $h_j$ gives $chevron.l phi | h_j chevron.r = sum_i c_i C_(i j)$, which inverts directly to the projection formula.
] <p10-amp-proof-twisted-intersection>

#proposition("One-dimensional localization formula for intersection numbers")[
  Let $X = PP^1 without cal(P)$ where $omega = dif log u$ has only simple (logarithmic) poles on the finite set $cal(P) subset.eq PP^1$ with non-integer residues $gamma_p := op("Res")_(z = p) omega in.not ZZ$ for all $p in cal(P)$. For any $phi_L in H^1 (X, nabla_omega)$ and $phi_R in H^1 (X, nabla_(-omega))$,
  $ chevron.l phi_L | phi_R chevron.r = sum_(p in cal(P)) op("Res")_(z = p)(psi_p phi_R), $
  where $psi_p$ is the unique local meromorphic Laurent solution to $nabla_omega psi_p = phi_L$ near $p$.
] <p10-amp-prop-1d-intersection>

#proof[
  In a local coordinate $t$ at $p in cal(P)$ with $omega = (gamma_p / t + O(1)) dif t$ and $phi_L = sum_(k >= k_0) a_k t^k dif t$, matching powers of $t$ in $dif psi_p + omega psi_p = phi_L$ determines each Laurent coefficient $b_k$ by dividing by $k + gamma_p != 0$ (since $gamma_p in.not ZZ$), giving a unique convergent Laurent solution $psi_p$. Choose pairwise disjoint disks $D_p subset.eq D'_p$ around each $p in cal(P)$ and smooth bump functions $h_p$ equal to $1$ on $D_p$ and $0$ outside $D'_p$. Then
  $ iota_c (phi_L) := phi_L - nabla_omega (sum_(p in cal(P)) h_p psi_p) = (1 - sum_(p in cal(P)) h_p) phi_L - sum_(p in cal(P)) (dif h_p) psi_p $
  is cohomologous to $phi_L$ and compactly supported in $X$. Because $phi_L and phi_R = 0$ on the complex curve $X$ and $dif(h_p psi_p phi_R) = (dif h_p) and psi_p phi_R$ on each annulus $D'_p without D_p$, Stokes' theorem with $partial(D'_p without D_p) = partial D'_p - partial D_p$ yields
  $ chevron.l phi_L | phi_R chevron.r = -1 / (2 pi i) sum_(p in cal(P)) integral_(D'_p without D_p) dif(h_p psi_p phi_R) = 1 / (2 pi i) sum_(p in cal(P)) integral.cont_(partial D_p) psi_p phi_R = sum_(p in cal(P)) op("Res")_(z = p)(psi_p phi_R). $
] <p10-amp-proof-1d-intersection>

#key-idea[
  A single geometric architecture connects modern amplitude theory: *spinor-helicity* (@p10-amp-def-spinor-helicity) reveals holomorphy in $4$-dimensional null kinematics; *twistor geometry* (@p10-amp-thm-penrose-ward) translates null incidence and anti-self-dual Yang--Mills into projective lines and holomorphic bundles on $CC PP^3$; *positive geometry* (@p10-amp-def-positive-geometry, @p10-amp-def-amplituhedron) recasts amplitudes as canonical logarithmic forms of totally nonnegative spaces; and *Chen iterated integrals, canonical $epsilon$-forms, and twisted cohomology* (@p10-amp-thm-henn-canonical, @p10-amp-thm-twisted-intersection) identify Feynman integrals and IBP reduction with finite-dimensional periods and intersection pairings on hypersurface complements.
]

#reference-note[
  See Elvang and Huang, *Scattering Amplitudes in Gauge Theory and Gravity* (Cambridge, 2015) for spinor-helicity and BCFW; Ward and Wells, *Twistor Geometry and Field Theory* (Cambridge, 1990) and Mason and Woodhouse, *Integrability, Self-Duality, and Twistor Theory* (Oxford, 1996) for twistors; Postnikov (2006), Arkani-Hamed and Trnka (2014), and Arkani-Hamed, Bai, and Lam (2017) for positive geometries and the Amplituhedron; and Goncharov (2001), Henn (2013), Mastrolia and Mizera (2019), and Weinzierl, *Feynman Integrals* (Springer, 2022) for polylogarithms, canonical differential equations, and twisted intersection theory.
]

== Exercises <p10-amp-sec-exercises>

#exercise("Non-adjacent 4-point MHV amplitude via BCFW")[
  Using the $[1, 4 chevron.r$-shift of @p10-amp-thm-bcfw, compute the color-ordered $4$-point amplitude $A_4 (1^-, 2^+, 3^-, 4^+)$ directly from the $3$-point amplitudes $A_3 (hat(1)^-, 2^+, (-hat(P))^-)$ and $A_3 (hat(P)^+, 3^-, hat(4)^+)$. Verify that the unique pole occurs at $[2 hat(1)(z_*)] = 0$, and simplify the product to $chevron.l 1 3 chevron.r^4 / (chevron.l 1 2 chevron.r chevron.l 2 3 chevron.r chevron.l 3 4 chevron.r chevron.l 4 1 chevron.r)$.
] <p10-amp-exer-bcfw-4pt>

#exercise("Klein quadric and Minkowski metric from twistor lines")[
  Given $x in MM_CC^"aff"$, choose $lambda_1 = (1, 0)$ and $lambda_2 = (0, 1)$ to form $Z_1 = (lambda_1, i x lambda_1)$ and $Z_2 = (lambda_2, i x lambda_2)$ spanning $L_x subset.eq PP TT$. Compute all six Pl#("\u{00FC}")cker coordinates $X^(A B) = Z_1^A Z_2^B - Z_2^A Z_1^B$, verify $X^(1 2) X^(3 4) - X^(1 3) X^(2 4) + X^(1 4) X^(2 3) = 0$, and express $det(x) = x^2$ in terms of $X^(3 4) / X^(1 2)$.
] <p10-amp-exer-twistor-klein>

#exercise("Canonical form of the 2-dimensional associahedron (pentagon)")[
  In ABHY kinematics for $n = 5$ with positive constants $c_(1 3), c_(1 4), c_(2 4) > 0$, set $(x, y) := (X_(1 3), X_(1 4))$ so that the five planar variables are $X_(1 3) = x$, $X_(1 4) = y$, $X_(2 4) = c_(1 3) - x + y$, $X_(2 5) = c_(1 3) + c_(1 4) - x$, and $X_(3 5) = c_(1 4) + c_(2 4) - y$. Determine the five vertices of the pentagon $cal(A)_2 = {X_(i j) >= 0}$, compute $Omega(cal(A)_2)$ by triangulating into three triangles via @p10-amp-prop-canonical-uniqueness, and verify that $Omega(cal(A)_2) = (1 / (X_(1 3) X_(1 4)) + 1 / (X_(1 4) X_(2 4)) + 1 / (X_(2 4) X_(2 5)) + 1 / (X_(2 5) X_(3 5)) + 1 / (X_(3 5) X_(1 3))) dif x and dif y$ has the correct residue on every edge.
] <p10-amp-exer-associahedron-pentagon>

#exercise("Twisted intersection number and contiguous relation for the Euler Beta function")[
  Consider the twist $u(z) = z^alpha (1 - z)^beta$ on $X = PP^1 without {0, 1, infinity}$ ($alpha, beta, alpha + beta in.not ZZ$) and set $phi := dif log(z / (z - 1)) = dif z / (z (1 - z))$.
  + Use @p10-amp-prop-1d-intersection to prove that $chevron.l phi | phi chevron.r = 1 / alpha + 1 / beta = (alpha + beta) / (alpha beta)$.
  + For $phi' := dif z / (1 - z)$, compute $chevron.l phi' | phi chevron.r = 1 / beta$ and deduce via @p10-amp-thm-twisted-intersection that $phi' = (alpha / (alpha + beta)) phi$ in $H^1 (X, nabla_omega)$; integrating against $u(z)$ over $[0, 1]$ for $op("Re")(alpha), op("Re")(beta) > 0$ (or over regularized Pochhammer cycles, then analytically continuing) recovers the Beta-function identity $B(alpha + 1, beta) = (alpha / (alpha + beta)) B(alpha, beta)$.
] <p10-amp-exer-intersection-beta>

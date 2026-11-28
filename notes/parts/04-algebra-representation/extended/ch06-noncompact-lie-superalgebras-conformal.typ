#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Noncompact Lie Representations, Lie Superalgebras, and Conformal Blocks <p4-note-noncompact-super>

Every irreducible unitary representation of a compact Lie group is finite-dimensional by the Peter--Weyl theorem (#part-ref(<co4-xe-sec-compact>, [Part IX, Extended Note 6]); #part-ref(<p7-note-abstract-harmonic>, [Part VII, Extended Note 4])), and for a *connected* compact Lie group it is classified by a dominant weight in the group's genuine (analytic) weight lattice (#part-ref(<co4-xe-sec-roots>, [Part IX, Extended Note 6])). Noncompact simple Lie groups (and semisimple groups with no compact simple factors)---such as $op("SL")(2, RR)$, the Lorentz group, and the conformal groups $op("SO")^+(d + 1, 1)$ and $op("SO")^+(d, 2)$---break this finiteness completely: their nontrivial unitary representations are *infinite-dimensional*, demanding algebraic control via Harish-Chandra $(frak(g), K)$-modules. Parallel to the infinite-dimensional chiral symmetries of #part-ref(<p4-note-inf-lie-qg>, [Part IV, Extended Note 5]) and Wigner's Poincar#("\u{00E9}") analysis in #part-ref(<p9-ih-sec-wigner>, [Part IX, Extended Note 7]), this note develops three tightly coupled pillars of modern mathematical physics: unitary representations of noncompact semisimple groups (culminating in Bargmann's classification for $op("SL")(2, RR)$), conformal field theory in $d >= 3$ dimensions (unitarity bounds, Dolan--Osborn conformal blocks, and the conformal bootstrap), and $ZZ_2$-graded *Lie superalgebras* (Berezinian calculus, Kac's classification, and BPS multiplet shortening).

== Structure of Noncompact Semisimple Lie Groups and Harish-Chandra Modules <p4-nls-sec-structure>

Let $G$ be a connected real semisimple Lie group with finite center and Lie algebra $frak(g)$ (#part-ref(<co4-unit-lie>, [Part IX Chapter 8])). Its Killing form $B(X, Y) := op("tr")(op("ad")_X op("ad")_Y)$ is nondegenerate, and it is negative definite if and only if $G$ is compact. When $G$ is noncompact, $B$ is indefinite, and a *Cartan involution* separates compact and noncompact directions cleanly.

#definition("Cartan involution and Cartan decomposition")[
  A *Cartan involution* of a real semisimple Lie algebra $frak(g)$ is a Lie algebra automorphism $theta : frak(g) -> frak(g)$ with $theta^2 = id$ such that the symmetric bilinear form $B_theta (X, Y) := -B(X, theta Y)$ is positive definite on $frak(g)$. Its $+1$ and $-1$ eigenspaces give the *Cartan decomposition*
  $ frak(g) = frak(k) plus.o frak(p), quad frak(k) := {X in frak(g) : theta X = X}, quad frak(p) := {X in frak(g) : theta X = -X}, $
  satisfying $[frak(k), frak(k)] subset.eq frak(k)$, $[frak(k), frak(p)] subset.eq frak(p)$, and $[frak(p), frak(p)] subset.eq frak(k)$. The form $B$ is negative definite on $frak(k)$, positive definite on $frak(p)$, and satisfies $B(frak(k), frak(p)) = 0$.
] <p4-nls-def-cartan>

Every real semisimple Lie algebra admits a Cartan involution, unique up to inner automorphism. For $frak(g) = frak(s l)(n, RR)$, the standard choice is $theta(X) = -X^top$, giving $frak(k) = frak(s o)(n)$ and $frak(p) = op("Sym")_0(n, RR)$ (real traceless symmetric matrices). Globally, for connected $G$ with finite center, $K := exp(frak(k))$ is a maximal compact subgroup and $(k, X) |-> k exp(X)$ is a diffeomorphism $K times frak(p) -> G$. When $G$ is simple and noncompact (more generally, semisimple with *no* compact simple factors---excluding products such as $op("SU")(2) times op("SL")(2, RR)$, whose finite-dimensional unitary representations factor through the compact component), the nonvanishing of $frak(p)$ in every simple factor rules out nontrivial finite-dimensional unitary representations.

#proposition("Absence of nontrivial finite-dimensional unitary representations")[
  Let $G$ be a connected noncompact simple Lie group. Every finite-dimensional continuous unitary representation $pi : G -> op("U")(V)$ is trivial.
] <p4-nls-prop-no-fd-unitary>

#proof[
  The differential $d pi : frak(g) -> frak(u)(V)$ is a real Lie algebra homomorphism, so $ker(d pi)$ is an ideal of the simple Lie algebra $frak(g)$. If $ker(d pi) = frak(g)$, then $pi$ is trivial since $G$ is connected. Suppose instead that $d pi$ is injective. Because $G$ is noncompact, $frak(p) != {0}$; pick a nonzero $X in frak(p)$. Since $theta$ is an automorphism with $theta X = -X$, we have $theta([X, Z]) = -[X, theta Z]$, and invariance of $B$ yields
  $ B_theta (op("ad")_X Y, Z) = -B([X, Y], theta Z) = B(Y, [X, theta Z]) = -B(Y, theta([X, Z])) = B_theta (Y, op("ad")_X Z). $
  Thus $op("ad")_X$ is $B_theta$-self-adjoint on $frak(g)$, hence diagonalizable over $RR$ with purely real eigenvalues. On the other hand, $frak(u)(V)$ carries the positive definite inner product $chevron.l A, B chevron.r := -op("tr")(A B) = op("tr")(A^* B)$, for which $chevron.l [A, B], C chevron.r = -chevron.l B, [A, C] chevron.r$. Consequently $op("ad")_(d pi(X))$ is skew-adjoint on $frak(u)(V)$ and on its invariant subspace $d pi(frak(g))$, so all its eigenvalues are purely imaginary. By injectivity of $d pi$, every eigenvalue of the diagonalizable operator $op("ad")_X$ is both real and purely imaginary, hence zero. Thus $op("ad")_X = 0$, placing $0 != X$ in the center of the simple algebra $frak(g)$, a contradiction.
]

To build infinite-dimensional unitary representations by parabolic induction, one refines the Cartan decomposition into an *Iwasawa decomposition*. Fix a maximal abelian subspace $frak(a) subset.eq frak(p)$. Since ${op("ad")_H : H in frak(a)}$ is a commuting family of $B_theta$-self-adjoint operators, $frak(g)$ decomposes into simultaneous eigenspaces
$ frak(g) = frak(g)_0 plus.o plus.o.big_(alpha in Sigma) frak(g)_alpha, quad frak(g)_alpha := {X in frak(g) : [H, X] = alpha(H) X text(" for all ") H in frak(a)}, $
where $Sigma subset.eq frak(a)^* without {0}$ is the *restricted root system* and $frak(g)_0 = frak(m) plus.o frak(a)$ with $frak(m) := Z_(frak(k))(frak(a))$. Choosing a hyperplane separating $Sigma$ into positive and negative roots $Sigma = Sigma^+ union.sq (-Sigma^+)$, define the nilpotent subalgebra $frak(n) := plus.o.big_(alpha in Sigma^+) frak(g)_alpha$.

#proposition("Lie-algebra Iwasawa decomposition")[
  With $frak(k)$, $frak(a)$, and $frak(n)$ as above, $frak(g)$ admits the vector-space direct sum decomposition $frak(g) = frak(k) plus.o frak(a) plus.o frak(n)$.
] <p4-nls-prop-iwasawa-alg>

#proof[
  First, $theta(frak(g)_alpha) = frak(g)_(-alpha)$ for every $alpha in Sigma$: if $X in frak(g)_alpha$ and $H in frak(a) subset.eq frak(p)$, then $[H, theta X] = -theta([H, X]) = -alpha(H) theta X$. For any $alpha in Sigma^+$ and $X in frak(g)_(-alpha)$, writing $X = (X + theta X) - theta X$ places $X + theta X in frak(k)$ and $-theta X in frak(g)_alpha subset.eq frak(n)$. Since $frak(g)_0 = frak(m) plus.o frak(a) subset.eq frak(k) + frak(a)$, it follows that $frak(g) = frak(k) + frak(a) + frak(n)$. To verify directness, suppose $X_k + H + X_n = 0$ with $X_k in frak(k)$, $H in frak(a)$, and $X_n in frak(n)$. Applying $theta$ gives $X_k - H + theta(X_n) = 0$; subtracting yields $2 H + X_n - theta(X_n) = 0$. The three summands lie in $frak(g)_0$, $plus.o.big_(alpha in Sigma^+) frak(g)_alpha$, and $plus.o.big_(alpha in Sigma^+) frak(g)_(-alpha)$, which are distinct weight spaces of $op("ad")_(frak(a))$. Hence $H = 0$ and $X_n = 0$, forcing $X_k = 0$.
]

#theorem("Global Iwasawa decomposition")[
  Let $K = exp(frak(k))$, $A = exp(frak(a))$, and $N = exp(frak(n))$ be the analytic subgroups of a connected semisimple Lie group $G$ corresponding to @p4-nls-prop-iwasawa-alg. Then $A$ is abelian, $N$ is nilpotent, $A N$ is a closed simply connected solvable subgroup, and the multiplication map
  $ K times A times N -> G, quad (k, a, n) |-> k a n $
  is a global diffeomorphism.
] <p4-nls-thm-iwasawa>

#proof-sketch[
  For $G = op("SL")(n, RR)$ with $K = op("SO")(n)$, $A$ positive diagonal matrices of determinant $1$, and $N$ unit upper triangular matrices, this is precisely the Gram--Schmidt orthogonalization of the columns of $g in op("SL")(n, RR)$. Because finite center does not guarantee a faithful linear representation (e.g., finite covers of $op("SL")(2, RR)$), one passes first to the adjoint group $op("Ad")(G)$: under a $B_theta$-adapted inner product and Lie's theorem on the solvable algebra $frak(a) plus.o frak(n)$, $op("Ad")(K)$ lies in orthogonal matrices, $op("Ad")(A)$ in positive diagonal matrices, and $op("Ad")(N)$ in unit upper triangular matrices. Thus $op("Ad")(A N)$ is closed in the upper triangular matrices with $op("Ad")(K) inter op("Ad")(A N) = {e}$, and lifting back to $G$ (using that $A N$ is simply connected and $Z(G) subset.eq K$) proves that $A N$ is closed in $G$ and $K inter A N = {e}$, establishing injectivity. Compactness of $K$ together with closedness of $A N$ makes $K A N$ closed in $G$, while left-$K$ and right-$A N$ translation of the differential at the identity (@p4-nls-prop-iwasawa-alg) shows that the multiplication map is a local diffeomorphism everywhere, hence $K A N$ is also open in connected $G$ and therefore equals $G$.
]

On an infinite-dimensional Hilbert space $cal(H)$, the Lie algebra $frak(g)$ of a unitary representation $(pi, cal(H))$ typically acts by unbounded operators: the G#("\u{00E5}")rding and smooth vectors $cal(H)^infinity$ form a dense invariant core on which each $d pi(X)$ ($X in frak(g)$) is skew-symmetric and essentially skew-adjoint (though $cal(H)^infinity$ is not in general the maximal skew-adjoint domain, and individual generators can remain bounded). Harish-Chandra resolved these domain issues by passing to the algebraic skeleton of $K$-finite vectors.

#definition("Admissible representations and Harish-Chandra (g, K)-modules")[
  Let $(pi, cal(H))$ be a continuous unitary representation of $G$. A vector $v in cal(H)$ is *$K$-finite* if $op("span")_CC (pi(K) v)$ is finite-dimensional; write $cal(H)_K subset.eq cal(H)$ for the subspace of $K$-finite vectors. The representation $pi$ is *admissible* if every irreducible representation $tau in hat(K)$ occurs with finite multiplicity in $cal(H)|_K$.
  Abstractly, a *$(frak(g), K)$-module* is a complex vector space $V$ equipped with a $frak(g)_CC$-module structure and a locally finite $K$-action such that:
  + $V$ decomposes as an algebraic direct sum of finite-dimensional irreducible $K$-representations;
  + the differential of the $K$-action equals the restriction of the $frak(g)_CC$-action to $frak(k)$;
  + $k dot.c (X dot.c v) = (op("Ad")_k X) dot.c (k dot.c v)$ for all $k in K$, $X in frak(g)$, and $v in V$.
  A *Harish-Chandra module* is a finitely generated admissible $(frak(g), K)$-module. It is *unitarizable* (or *unitary*) if it carries a positive definite Hermitian inner product $chevron.l dot, dot chevron.r$ invariant under $K$ and satisfying $chevron.l X v, w chevron.r + chevron.l v, X w chevron.r = 0$ for all real $X in frak(g)$.
] <p4-nls-def-hc-module>

#theorem("Harish-Chandra correspondence for unitary representations")[
  Let $G$ be a connected semisimple Lie group with finite center.
  + Every irreducible unitary representation $(pi, cal(H))$ of $G$ is admissible, every $K$-finite vector is analytic (hence $cal(H)_K subset.eq cal(H)^infinity$), and $cal(H)_K$ is an irreducible unitary Harish-Chandra $(frak(g), K)$-module on which the center $Z(frak(g)_CC)$ of $U(frak(g)_CC)$ acts by a scalar *infinitesimal character*.
  + Two irreducible unitary representations $(pi_1, cal(H)_1)$ and $(pi_2, cal(H)_2)$ of $G$ are unitarily equivalent if and only if $(cal(H)_1)_K tilde.equiv (cal(H)_2)_K$ as $(frak(g), K)$-modules.
  + Conversely, every irreducible unitary $(frak(g), K)$-module $V$ integrates uniquely (up to unitary equivalence) to an irreducible unitary representation of $G$ on the Hilbert-space completion of $V$.
] <p4-nls-thm-hc>

#proof-sketch[
  Admissibility and analyticity of $K$-finite vectors are Harish-Chandra's deep analytic theorems (using elliptic regularity for the $K$-invariant elliptic operator $Delta_K = -C + 2 C_K$, where $C$ and $C_K$ are the Casimir operators of $frak(g)$ and $frak(k)$). Because $cal(H)_K$ is dense in $cal(H)$ and an irreducible unitary $(frak(g), K)$-module carries a unique invariant Hermitian form up to positive scalar rescaling (by Schur's lemma), any algebraic $(frak(g), K)$-module isomorphism rescales to an isometry preserving matrix coefficients of analytic vectors, hence extends by continuity to a unitary intertwiner of $G$-representations. Conversely, given a unitary $(frak(g), K)$-module $V$, Nelson's Laplacian $Delta_K$ acts diagonally with nonnegative eigenvalues on each $K$-isotypic component, ensuring that every $v in V$ is an analytic vector for $frak(g)$; Nelson's integrability theorem then exponentiates the skew-symmetric $frak(g)$-action to a unitary representation of the universal cover $tilde(G)$, which descends to $G$ because $V$ already carries a compatible $K$-action.
]

#key-idea[
  Harish-Chandra's theorem reduces the analytic problem of classifying the unitary dual $hat(G)$ of a noncompact semisimple Lie group to pure representation theory: classify irreducible $(frak(g), K)$-modules algebraically, then determine which ones admit a positive definite $frak(g)$-invariant Hermitian form.
] <p4-nls-key-noncompact>

== Bargmann's Classification of Unitary Representations of SL(2, R) <p4-nls-sec-bargmann>

The prototype of the entire theory is $G = op("SL")(2, RR)$, with $K = op("SO")(2)$ and real Lie algebra $frak(g) = frak(s l)(2, RR) = op("span")_RR {h, e, f}$, where $h = mat(1, 0; 0, -1)$, $e = mat(0, 1; 0, 0)$, $f = mat(0, 0; 1, 0)$, with Cartan decomposition $frak(k) = RR (e - f)$ and $frak(p) = RR h plus.o RR (e + f)$. To diagonalize $K = {r_theta := exp(theta (e - f)) : theta in RR / 2 pi ZZ}$, pass to the *Cayley basis* of $frak(g)_CC = frak(s l)(2, CC)$:
$ H := -i (e - f), quad E := frac(1, 2) (h + i (e + f)), quad F := frac(1, 2) (h - i (e + f)). $
Using $[e - f, h] = -2 (e + f)$, $[e - f, e + f] = 2 h$, and $[h, e + f] = 2 (e - f)$, one verifies directly the standard $frak(s l)_2$ commutation relations $[H, E] = 2 E$, $[H, F] = -2 F$, and $[E, F] = H$. Because every real $X in frak(s l)(2, RR)$ acts skew-symmetrically ($X^* = -X$) on a unitary $(frak(g), K)$-module, the Cayley generators obey the *noncompact adjoint relations*
$ H^* = H, quad E^* = -F, quad F^* = -E. $
Compare this with compact $op("SU")(2)$ (#part-ref(<p5-note-lie-reps>, [Part IX, Extended Note 6])), where $E^* = +F$: the single minus sign in $E^* = -F$ reverses the positivity inequality and unlocks infinite-dimensional unitary spectra. The normalized *quadratic Casimir element* in $Z(frak(s l)(2, CC))$ is
$ C := frac(1, 4) H^2 + frac(1, 2) (E F + F E) = frac(1, 4) H^2 + frac(1, 2) H + F E = frac(1, 4) H^2 - frac(1, 2) H + E F. $
In the real basis, $C = frac(1, 4) h^2 + frac(1, 2) (e f + f e)$; it is central ($[C, H] = [C, E] = [C, F] = 0$) and symmetric ($C^* = C$).

#lemma("Casimir identities and weight-raising norm bounds")[
  Let $V$ be an irreducible unitary $(frak(s l)(2, RR), op("SO")(2))$-module. Then:
  + $V = plus.o.big_(n in S) V_n$ decomposes orthogonally into $1$-dimensional $H$-eigenspaces $V_n = ker(H - n)$, where $S subset.eq ZZ$ is a nonempty unbroken arithmetic progression of step $2$ (all weights have the same parity).
  + $C$ acts on $V$ by a real scalar $lambda in RR$, and for every $n in S$ and $v_n in V_n$,
    $ ||E v_n||^2 = (frac(n (n + 2), 4) - lambda) ||v_n||^2 >= 0, quad ||F v_n||^2 = (frac(n (n - 2), 4) - lambda) ||v_n||^2 >= 0. $
  + Consequently, for $n in S$: $n + 2 in S$ iff $lambda < n (n + 2) / 4$, and $n - 2 in S$ iff $lambda < n (n - 2) / 4$.
] <p4-nls-lem-casimir-norms>

#proof[
  Since $r_theta = exp(theta (e - f)) = exp(i theta H)$ and $r_(2 pi) = I$, the $K$-finiteness of $V$ decomposes $V = plus.o.big_(n in S) V_n$ into $H$-eigenspaces with $S subset.eq ZZ$, mutually orthogonal because $H^* = H$. By Schur's lemma on countable-dimensional irreducible modules (Dixmier's lemma; #part-ref(<co4-unit-representation>, [Part IV Chapter 6])), the central element $C$ acts by a scalar $lambda in CC$, which is real since $C^* = C$. Pick any nonzero $v_(n_0) in V_(n_0)$. From $C = frac(1, 4) H^2 + frac(1, 2) H + F E = frac(1, 4) H^2 - frac(1, 2) H + E F$, we obtain for every $v_n in V_n$
  $ F E v_n = (lambda - frac(n (n + 2), 4)) v_n, quad E F v_n = (lambda - frac(n (n - 2), 4)) v_n. $
  By induction on $r >= 0$, the subspace $W := op("span")_CC {E^r v_(n_0), F^r v_(n_0) : r >= 0}$ is closed under $H$, $E$, and $F$ (since $F E^r v_(n_0)$ is a scalar multiple of $E^(r - 1) v_(n_0)$ and $E F^r v_(n_0)$ is a scalar multiple of $F^(r - 1) v_(n_0)$), hence $W$ is a nonzero $(frak(g), K)$-submodule. Irreducibility forces $V = W$, so $dim V_n = 1$ for all $n in S$ and $S$ is an unbroken step-$2$ progression. Finally, using $E^* = -F$ and $F^* = -E$,
  $ ||E v_n||^2 = chevron.l E v_n, E v_n chevron.r = -chevron.l F E v_n, v_n chevron.r = (frac(n (n + 2), 4) - lambda) ||v_n||^2 >= 0, $
  and similarly $||F v_n||^2 = -chevron.l E F v_n, v_n chevron.r = (n (n - 2) / 4 - lambda) ||v_n||^2 >= 0$. Positive definiteness implies $E v_n != 0$ iff $||E v_n||^2 > 0$, i.e., $lambda < n (n + 2) / 4$, and symmetrically for $F v_n$.
]

#theorem("Bargmann's classification of the unitary dual of SL(2, R)")[
  Up to unitary equivalence, the irreducible unitary representations of $op("SL")(2, RR)$ (equivalently, irreducible unitary $(frak(s l)(2, RR), op("SO")(2))$-modules) are completely exhausted by the following pairwise inequivalent families:
  + *Trivial representation* $bold(1)$: $S = {0}$, $lambda = 0$.
  + *Spherical (even) principal series* $cal(P)^+_(i nu)$ ($nu >= 0$): $S = 2 ZZ$, $lambda = -(1 + nu^2) / 4 <= -1 / 4$.
  + *Nonspherical (odd) principal series* $cal(P)^-_(i nu)$ ($nu > 0$): $S = 2 ZZ + 1$, $lambda = -(1 + nu^2) / 4 < -1 / 4$.
  + *Complementary series* $cal(C)_s$ ($0 < s < 1$): $S = 2 ZZ$, $lambda = (s^2 - 1) / 4 in (-1 / 4, 0)$.
  + *Discrete series* $D_k^+$ and $D_k^-$ ($k in ZZ_(>= 2)$) and *limits of discrete series* $D_1^+$ and $D_1^-$: $lambda = k (k - 2) / 4$, with $S = {k, k + 2, k + 4, dots}$ for $D_k^+$ (lowest-weight) and $S = {-k, -k - 2, -k - 4, dots}$ for $D_k^-$ (highest-weight).
] <p4-nls-thm-bargmann>

#proof[
  *Necessity.* By @p4-nls-lem-casimir-norms, any irreducible unitary $(frak(g), K)$-module is determined by the pair $(S, lambda)$, and the positivity inequalities read $lambda < q(n + 1)$ (to step up) and $lambda < q(n - 1)$ (to step down), where $q(m) := (m^2 - 1) / 4$. Consider the four possibilities for boundedness of $S$:
  - *Case 1 ($S$ bounded both above and below):* Let $n_("min") <= n_("max")$ be the endpoints. Then $F v_(n_("min")) = 0$ and $E v_(n_("max")) = 0$ force $n_("min")(n_("min") - 2) = 4 lambda = n_("max")(n_("max") + 2)$. Rewriting gives $(n_("max") + n_("min"))(n_("max") - n_("min") + 2) = 0$, so $n_("max") = -n_("min") >= 0$. If $n_("max") >= 1$, then $n_("min") <= -1$ gives $lambda = n_("max")(n_("max") + 2) / 4 >= 3 / 4$, violating $||E v_(n_("min"))||^2 >= 0$ since $n_("min")(n_("min") + 2) / 4 < n_("max")(n_("max") + 2) / 4$. Hence $n_("min") = n_("max") = 0$, $S = {0}$, $lambda = 0$ (the trivial representation).
  - *Case 2 ($S$ unbounded in both directions):* If $S = 2 ZZ$, we need $lambda < q(m)$ for every odd $m = n + 1$; the minimum is $q(plus.minus 1) = 0$, giving $lambda < 0$. Parametrizing $lambda = (s^2 - 1) / 4$ separates $lambda <= -1 / 4$ ($s = i nu$, $nu >= 0$, spherical principal series) from $-1 / 4 < lambda < 0$ ($0 < s < 1$, complementary series). If $S = 2 ZZ + 1$, we need $lambda < q(m)$ for every even $m = n + 1$; the minimum is $q(0) = -1 / 4$, giving $lambda < -1 / 4$, i.e., $lambda = -(1 + nu^2) / 4$ with $nu > 0$ (nonspherical principal series).
  - *Case 3 ($S$ bounded below only):* Let $k := min S$, so $S = {k + 2 r : r in NN}$ and $F v_k = 0$, forcing $lambda = k (k - 2) / 4$. For every $r >= 0$, stepping up from $n = k + 2 r$ requires $((k + 2 r)(k + 2 r + 2) - k (k - 2)) / 4 = (r + 1)(k + r) > 0$. At $r = 0$ this forces $k >= 1$, which simultaneously makes $(r + 1)(k + r) > 0$ for all $r >= 0$ and keeps $||F v_(k + 2 r)||^2 = r (k + r - 1) ||v_(k + 2 r)||^2 >= 0$. This yields $D_k^+$ ($k >= 2$) and the limit $D_1^+$ ($k = 1$, $lambda = -1 / 4$).
  - *Case 4 ($S$ bounded above only):* Setting $-k := max S$ so $E v_(-k) = 0$ gives $lambda = k (k - 2) / 4$ and $||F v_(-k - 2 r)||^2 = (r + 1)(k + r) ||v_(-k - 2 r)||^2 > 0$ for all $r >= 0$ iff $k >= 1$, yielding $D_k^-$ ($k >= 2$) and $D_1^-$.
  *Sufficiency and uniqueness.* For every listed pair $(S, lambda)$, let $V = plus.o.big_(n in S) CC v_n$ with orthonormal basis $chevron.l v_m, v_n chevron.r = delta_(m n)$. Define $H v_n := n v_n$, and set
  $ E v_n := sqrt(frac(n (n + 2), 4) - lambda) v_(n + 2), quad F v_n := -sqrt(frac(n (n - 2), 4) - lambda) v_(n - 2), $
  interpreting $v_(n plus.minus 2) := 0$ when $n plus.minus 2 in.not S$ (in which case the radicand vanishes identically). Direct substitution checks $[H, E] = 2 E$, $[H, F] = -2 F$, and $[E, F] v_n = ((n (n + 2) - n (n - 2)) / 4) v_n = n v_n = H v_n$ (including at endpoints $n = plus.minus k$ where $lambda = k (k - 2) / 4$), while $chevron.l E v_n, v_(n + 2) chevron.r = chevron.l v_n, -F v_(n + 2) chevron.r$ proves $E^* = -F$ and $H^* = H$. Every transition amplitude between adjacent weights in $S$ is strictly positive, so $V$ is irreducible; distinct listed pairs have different $(S, lambda)$, hence are inequivalent. Globalization to $op("SL")(2, RR)$ follows from @p4-nls-thm-hc.
]

#data-table(
  columns: (1.5fr, 1.3fr, 1.4fr, 1.8fr),
  header: ([Family], [$K$-weights $S$], [Casimir $lambda$], [Geometric realization]),
  (
    ([Trivial $bold(1)$], [${0}$], [$0$], [Constants on $op("SL")(2, RR)$]),
    ([Spherical principal $cal(P)^+_(i nu)$ ($nu >= 0$)], [$2 ZZ$], [$-(1 + nu^2) / 4 <= -1 / 4$], [Parabolic induction on $L^2(S^1)$ (even)]),
    ([Nonspherical principal $cal(P)^-_(i nu)$ ($nu > 0$)], [$2 ZZ + 1$], [$-(1 + nu^2) / 4 < -1 / 4$], [Parabolic induction on $L^2(S^1)$ (odd)]),
    ([Complementary $cal(C)_s$ ($0 < s < 1$)], [$2 ZZ$], [$(s^2 - 1) / 4 in (-1 / 4, 0)$], [Nonlocal Riesz kernel on $S^1$]),
    ([Discrete $D_k^plus.minus$ ($k >= 2$) / limits $D_1^plus.minus$], [$plus.minus (k + 2 NN)$], [$k (k - 2) / 4$], [Weighted Bergman $A_k^2(HH)$ / Hardy $H^2(HH)$]),
  ),
)

#remark("Plancherel support, temperedness, and the Selberg eigenvalue conjecture")[
  In the Plancherel decomposition of $L^2(op("SL")(2, RR))$, the Plancherel measure is supported exclusively on the *tempered* spectrum: the principal series $cal(P)^(plus.minus)_(i nu)$ contribute the continuous spectrum and the square-integrable discrete series $D_k^(plus.minus)$ ($k >= 2$) appear as discrete atoms. The limits of discrete series $D_1^(plus.minus)$ are tempered (sitting at the boundary $nu = 0$ where the odd principal series splits as $cal(P)^-_0 tilde.equiv D_1^+ plus.o D_1^-$), yet carry zero Plancherel mass (no atoms). The *complementary series* $cal(C)_s$ ($0 < s < 1$, Casimir eigenvalue $lambda = (s^2 - 1) / 4$) is non-tempered (its matrix coefficients decay too slowly for $L^(2 + epsilon)(G)$), yet it appears in $L^2(Gamma backslash op("SL")(2, RR))$ precisely when a hyperbolic surface $Gamma backslash HH$ has small $K$-fixed hyperbolic Laplacian eigenvalue $lambda_1 = -lambda = (1 - s^2) / 4 in (0, 1 / 4)$---linking Bargmann's classification directly to Selberg's $1 / 4$ conjecture.
] <p4-nls-rem-plancherel>

== Conformal Group, Radial Quantization, and Unitarity Bounds <p4-nls-sec-conformal>

Higher-dimensional conformal field theory (CFT) is governed by the noncompact orthogonal group $op("SO")^+(d + 1, 1)$ in Euclidean signature $(d, 0)$, or $op("SO")^+(d, 2)$ in Lorentzian signature $(d - 1, 1)$. For $d >= 3$, Liouville's theorem asserts that every local conformal diffeomorphism extends globally on the *conformal compactification* (the sphere $S^d$ in Euclidean signature, or $(S^(d - 1) times S^1) / ZZ_2$ in Lorentzian signature) to a M#("\u{00F6}")bius transformation generated by translations, rotations/Lorentz boosts, dilatations, and special conformal transformations.

#definition("Conformal group and conformal Lie algebra")[
  Let $(RR^(p, q), eta)$ be flat space of dimension $d = p + q >= 3$ with metric $eta_(mu nu)$ (Euclidean $eta = delta$ or Lorentzian $eta = op("diag")(-1, 1, dots, 1)$). The identity component of the conformal group acting globally on the conformal compactification is the projective orthogonal group $op("PSO")^+(p + 1, q + 1)$ (quotienting $op("SO")^+(p + 1, q + 1)$ by the finite kernel ${plus.minus I}$ when $p + 1$ and $q + 1$ are both even), whose Lie algebra $frak(s o)(p + 1, q + 1)$ is spanned by translations $P_mu$, rotations $M_(mu nu) = -M_(nu mu)$, dilatation $D$, and special conformal generators $K_mu$ ($mu, nu = 1, dots, d$), satisfying $[P_mu, P_nu] = 0$, $[K_mu, K_nu] = 0$, $[M_(mu nu), D] = 0$,
  $ [D, P_mu] = P_mu, quad [D, K_mu] = -K_mu, quad [K_mu, P_nu] = 2 (eta_(mu nu) D - M_(mu nu)), $
  together with the $frak(s o)(p, q)$ relations $[M_(mu nu), P_rho] = eta_(nu rho) P_mu - eta_(mu rho) P_nu$, $[M_(mu nu), K_rho] = eta_(nu rho) K_mu - eta_(mu rho) K_nu$, and
  $ [M_(mu nu), M_(rho sigma)] = eta_(nu rho) M_(mu sigma) - eta_(mu rho) M_(nu sigma) - eta_(nu sigma) M_(mu rho) + eta_(mu sigma) M_(nu rho). $
  These assemble into the standard $frak(s o)(p + 1, q + 1)$ generators $J_(A B) = -J_(B A)$ ($A, B in {1, dots, d + 2}$) with ambient metric $hat(eta)_(A B) = op("diag")(eta_(mu nu), +1, -1)$ via $M_(mu nu) = J_(mu nu)$, $D = J_(d + 2, d + 1)$, $P_mu = J_(mu, d + 1) + J_(mu, d + 2)$, and $K_mu = J_(mu, d + 1) - J_(mu, d + 2)$.
] <p4-nls-def-conformal-alg>

In Euclidean CFT ($eta_(mu nu) = delta_(mu nu)$), *radial quantization* foliates $RR^d without {0} tilde.equiv RR times S^(d - 1)$ by concentric spheres of radius $r = e^tau$, identifying the Weyl-rescaled flat metric $d r^2 + r^2 d Omega_(d - 1)^2 = e^(2 tau)(d tau^2 + d Omega_(d - 1)^2)$ with the cylinder $RR times S^(d - 1)$. Dilatations $D$ generate cylinder time translations, and Euclidean reflection positivity across the unit sphere $tau |-> -tau$ (inversion $x |-> x / ||x||^2$, exchanging $P_mu$ and $K_mu$ and reversing $D$) defines the *BPZ Hermitian conjugation*:
$ D^dagger = D, quad P_mu^dagger = K_mu, quad K_mu^dagger = P_mu, quad M_(mu nu)^dagger = -M_(mu nu). $
One checks immediately that $dagger$ preserves every commutation relation in @p4-nls-def-conformal-alg. Within the complexified conformal algebra $frak(s o)(d + 2, CC)$, the skew-Hermitian condition $X^dagger = -X$ selects the real form $frak(s o)(d, 2)$ (spanned by $M_(mu nu)$, $i D$, $P_mu - K_mu$, and $i (P_mu + K_mu)$), so radial-quantization unitarity in Euclidean CFT is equivalent to unitary lowest-weight representations of the Lorentzian conformal algebra $frak(s o)(d, 2)$ after Wick rotation.

By the *state--operator correspondence*, local operators inserted at the origin define states on $S^(d - 1)$: a *primary state* $|cal(O) chevron.r$ transforms in a finite-dimensional irreducible $op("SO")(d)$-representation $R$ with scaling dimension $Delta in RR$ and satisfies $D |cal(O) chevron.r = Delta |cal(O) chevron.r$ and $K_mu |cal(O) chevron.r = 0$ ($mu = 1, dots, d$). Acting repeatedly with $P_mu$ builds *descendant states* $P_(mu_1) dots.c P_(mu_k) |cal(O) chevron.r$ of dimension $Delta + k$. Algebraically, they span the *conformal Verma module* $V(Delta, R) := U(frak(s o)(d + 2, CC)) times.o_(U(frak(p)_0)) R_Delta$, induced from the parabolic subalgebra $frak(p)_0 = frak(s o)(d)_CC plus.o CC D plus.o op("span")_CC {K_mu}$. Unitarity requires the BPZ inner product on $V(Delta, R)$ to be positive semidefinite (quotienting by null states yields the physical irreducible module). We first compute the $frak(s o)(d)$ Casimir on symmetric traceless tensors.

#lemma("Quadratic Casimir of so(d) on symmetric traceless tensors")[
  Let $V_ell$ ($ell in NN$) be the irreducible $op("SO")(d)$-representation of rank-$ell$ symmetric traceless tensors, with vector action $M_(alpha beta) e_mu = delta_(beta mu) e_alpha - delta_(alpha mu) e_beta$. Then the $frak(s o)(d)$ quadratic Casimir $C_2^(frak(s o)(d)) := -frac(1, 2) sum_(alpha, beta = 1)^d M_(alpha beta) M_(alpha beta)$ acts on $V_ell$ by $C_2^(frak(s o)(d))|_(V_ell) = ell (ell + d - 2)$.
] <p4-nls-lem-sod-casimir>

#proof[
  Pick a nonzero null complex vector $z in CC^d$ with $sum_(mu = 1)^d z_mu^2 = 0$ (possible for $d >= 2$). Then $z^(times.o ell) in V_ell times.o CC$ is nonzero, symmetric, and traceless. Since $M_(alpha beta) z = z_beta e_alpha - z_alpha e_beta$, applying $-frac(1, 2) sum_(alpha, beta) M_(alpha beta)^2$ by the Leibniz rule produces two kinds of terms:
  - On any single tensor factor ($ell$ choices), $-frac(1, 2) sum_(alpha, beta) M_(alpha beta)(z_beta e_alpha - z_alpha e_beta) = -sum_(alpha, beta) z_beta M_(alpha beta) e_alpha = -sum_(alpha, beta) z_beta (delta_(beta alpha) e_alpha - delta_(alpha alpha) e_beta) = (d - 1) z$, contributing $ell (d - 1) z^(times.o ell)$.
  - On any ordered pair of distinct factors ($ell (ell - 1)$ choices), $-frac(1, 2) sum_(alpha, beta) (z_beta e_alpha - z_alpha e_beta) times.o (z_beta e_alpha - z_alpha e_beta) = -sum_(alpha, beta) (z_beta^2 e_alpha times.o e_alpha - z_alpha z_beta e_beta times.o e_alpha) = +z times.o z$, because $sum_beta z_beta^2 = 0$.
  Summing both contributions gives $(ell (d - 1) + ell (ell - 1)) z^(times.o ell) = ell (ell + d - 2) z^(times.o ell)$. Since $V_ell$ is irreducible, $C_2^(frak(s o)(d))$ acts by this scalar on all of $V_ell$.
]

#theorem("Conformal unitarity bounds")[
  In a unitary $d$-dimensional CFT ($d >= 3$), the scaling dimension $Delta$ of a primary operator in the spin-$ell$ symmetric traceless tensor representation $V_ell$ satisfies:
  + *Scalars ($ell = 0$):* Either $Delta = 0$ (with $P_mu |phi chevron.r = 0$, corresponding to the identity operator $bold(1)$ when the conformally invariant vacuum is unique) or $Delta >= (d - 2) / 2$; on the $Delta > 0$ branch, equality $Delta = (d - 2) / 2$ holds if and only if $P^2 |phi chevron.r = 0$ (a free massless scalar field obeying $square phi = 0$).
  + *Spin-$ell$ tensors ($ell >= 1$):* $Delta >= ell + d - 2 > 0$, with equality if and only if the divergence descendant vanishes: $sum_(mu = 1)^d P_mu |cal(O)_(mu mu_2 dots.c mu_ell) chevron.r = 0$ (a conserved current for $ell = 1$, or a conserved symmetric traceless spin-$2$ tensor---such as the stress-energy tensor---for $ell = 2$).
] <p4-nls-thm-unitarity-bounds>

#proof[
  *(1) Scalar primaries ($ell = 0$).* Normalize $chevron.l phi | phi chevron.r = 1$ with $M_(mu nu) |phi chevron.r = 0$. At level $1$, $||P_mu |phi chevron.r||^2 = chevron.l phi | K_mu P_mu | phi chevron.r = chevron.l phi | [K_mu, P_mu] | phi chevron.r = 2 Delta >= 0$, so $Delta >= 0$, with equality iff $P_mu |phi chevron.r = 0$ for all $mu$. At level $2$, for $P^2 := sum_(mu = 1)^d P_mu P_mu$,
  $
    [K_nu, P^2] &= sum_(mu = 1)^d ([K_nu, P_mu] P_mu + P_mu [K_nu, P_mu]) \
    &= 2 sum_(mu = 1)^d ((delta_(nu mu) D - M_(nu mu)) P_mu + P_mu (delta_(nu mu) D - M_(nu mu))).
  $
  Moving $D$ and $M_(nu mu)$ to the right via $[D, P_nu] = P_nu$ and $sum_mu [M_(nu mu), P_mu] = sum_mu (delta_(mu mu) P_nu - delta_(nu mu) P_mu) = (d - 1) P_nu$ gives $[K_nu, P^2] = 4 P_nu (D - (d - 2) / 2) - 4 sum_(mu = 1)^d P_mu M_(nu mu)$. Applying this to $|phi chevron.r$ yields $K_nu P^2 |phi chevron.r = 4 (Delta - (d - 2) / 2) P_nu |phi chevron.r$. Contracting with $K_nu$ and summing over $nu = 1, dots, d$ gives
  $
    ||P^2 |phi chevron.r||^2 &= chevron.l phi | K^2 P^2 | phi chevron.r = 4 (Delta - frac(d - 2, 2)) sum_(nu = 1)^d chevron.l phi | K_nu P_nu | phi chevron.r \
    &= 8 d Delta (Delta - frac(d - 2, 2)) >= 0.
  $
  Hence any scalar with $Delta > 0$ (excluding the $Delta = 0$ translation-invariant vacuum sector) obeys $Delta >= (d - 2) / 2$, with equality iff $P^2 |phi chevron.r = 0$.
  *(2) Spin-$ell$ primaries ($ell >= 1$).* Identify the space of level-$1$ descendants ${sum_(mu, i) c_(mu, i) P_mu |cal(O)_i chevron.r}$ with $V_1 times.o V_ell$, where ${e_mu}$ and ${|cal(O)_i chevron.r}$ are orthonormal bases of $V_1$ and $V_ell$. For $bold(c) = sum_(mu, i) c_(mu, i) e_mu times.o |cal(O)_i chevron.r$, the norm squared of $|psi chevron.r = sum_(mu, i) c_(mu, i) P_mu |cal(O)_i chevron.r$ is
  $
    ||psi||^2 &= sum_(mu, nu, i, j) overline(c_(mu, i)) c_(nu, j) chevron.l cal(O)_i | [K_mu, P_nu] | cal(O)_j chevron.r \
    &= 2 chevron.l bold(c), (Delta dot.c id + A) bold(c) chevron.r,
  $
  where $chevron.l e_mu times.o u, A (e_nu times.o v) chevron.r := -chevron.l u, M_(mu nu) v chevron.r$. Because $chevron.l e_mu, M_(alpha beta)^((1)) e_nu chevron.r = delta_(alpha mu) delta_(beta nu) - delta_(beta mu) delta_(alpha nu)$, we have $sum_(alpha, beta) chevron.l e_mu, M_(alpha beta)^((1)) e_nu chevron.r M_(alpha beta)^((ell)) = 2 M_(mu nu)^((ell))$, so $A$ coincides with the Casimir cross-term:
  $
    A &= -frac(1, 2) sum_(alpha, beta = 1)^d M_(alpha beta)^((1)) times.o M_(alpha beta)^((ell)) \
    &= frac(1, 2) (C_2^(frak(s o)(d))|_(V_1 times.o V_ell) - C_2^(frak(s o)(d))|_(V_1) - C_2^(frak(s o)(d))|_(V_ell)).
  $
  For every $ell >= 1$, $V_1 times.o V_ell$ contains the divergence subrepresentation $V_(ell - 1)$ (contracting the $P_mu$ index with one index of $V_ell$). By @p4-nls-lem-sod-casimir, the eigenvalue of $A$ on $V_(ell - 1)$ is $frac(1, 2)((ell - 1)(ell + d - 3) - (d - 1) - ell (ell + d - 2)) = -(ell + d - 2)$. Thus on $V_(ell - 1) subset.eq V_1 times.o V_ell$, $||psi||^2 = 2 (Delta - (ell + d - 2)) ||bold(c)||^2 >= 0$, forcing $Delta >= ell + d - 2$, with equality iff the divergence state is null.
]

#remark("Sufficiency of unitarity bounds and 2D Virasoro enhancement")[
  Mack (1977) and Minwalla (1998) proved that the bounds in @p4-nls-thm-unitarity-bounds are not only necessary at levels $1$ and $2$, but *sufficient* for positive semidefiniteness at all descendant levels of $V(Delta, V_ell)$ (with analogous bounds for spinor and mixed-symmetry representations). In $d = 2$, local orientation-preserving conformal maps are locally univalent holomorphic functions (#part-ref(<cha-c03>, [Part VII Chapter 3])), whose infinitesimal generators enlarge $frak(s o)(3, 1) tilde.equiv frak(s l)(2, CC)$ to two copies of the Witt algebra---centrally extending at the quantum level to two copies of the Virasoro algebra (#part-ref(<p4-note-inf-lie-qg>, [Part IV, Extended Note 5])); the global $frak(s l)(2, CC)$ bounds reduce to $Delta >= ell$, while Virasoro unitarity imposes the much tighter Friedan--Qiu--Shenker quantization of central charge $c < 1$.
] <p4-nls-rem-mack>

== Conformal Blocks, Dolan--Osborn Casimir Equation, and the Conformal Bootstrap <p4-nls-sec-bootstrap>

Conformal symmetry fixes two- and three-point functions of scalar primaries completely up to OPE coefficients $lambda_(i j k)$, but four points $x_1, x_2, x_3, x_4 in RR^d$ admit two independent conformally invariant *cross-ratios*:
$ u := frac(x_(1 2)^2 x_(3 4)^2, x_(1 3)^2 x_(2 4)^2) = z overline(z), quad v := frac(x_(1 4)^2 x_(2 3)^2, x_(1 3)^2 x_(2 4)^2) = (1 - z)(1 - overline(z)), $
where $x_(i j) := ||x_i - x_j||_2$. Invariance under inversions $x_i |-> x_i / ||x_i||_2^2$ holds because $|x_i' - x_j'|^2 = x_(i j)^2 / (x_i^2 x_j^2)$, cancelling all $x_i^2$ factors between numerator and denominator. Mapping $x_1 |-> 0$, $x_3 |-> e_1$, $x_4 |-> infinity$ places $x_2$ in a $2$-plane identified with $CC$ at coordinate $z$ (with complex conjugate $overline(z)$). For scalar primaries $phi_i$ of dimensions $Delta_i$ (writing $Delta_(i j) := Delta_i - Delta_j$), conformal covariance forces
$
  chevron.l phi_1(x_1) phi_2(x_2) phi_3(x_3) phi_4(x_4) chevron.r &= frac(1, x_(1 2)^(Delta_1 + Delta_2) x_(3 4)^(Delta_3 + Delta_4)) \
  &quad times (frac(x_(2 4), x_(1 4)))^(Delta_(1 2)) (frac(x_(1 4), x_(1 3)))^(Delta_(3 4)) g(u, v).
$
Inserting the convergent operator product expansion (OPE) $phi_1(x_1) phi_2(x_2) = sum_(cal(O)) lambda_(1 2 cal(O)) C_(cal(O))(x_(1 2), partial_2) cal(O)(x_2)$---equivalently inserting the orthogonal projection $cal(P)_(Delta, ell)$ onto each irreducible conformal multiplet $L(Delta, V_ell)$ (the irreducible quotient of $V(Delta, V_ell)$ by null descendants, coinciding with $V(Delta, V_ell)$ away from shortening thresholds) between $phi_1 phi_2$ and $phi_3 phi_4$---decomposes $g(u, v)$ into universal kinematic *conformal blocks* (in an orthonormal basis of exchanged primaries, or more generally contracting with the inverse two-point metric $g^(cal(O) cal(O)')$):
$ g(u, v) = sum_(cal(O)) lambda_(1 2 cal(O)) lambda_(3 4 cal(O)^dagger) G_(Delta, ell)^(Delta_(1 2), Delta_(3 4))(u, v). $
Dolan and Osborn discovered that each conformal block is an eigenfunction of a second-order PDE coming from the quadratic Casimir of $frak(s o)(d + 1, 1)$.

#proposition("Conformal Casimir eigenvalue on primary multiplets")[
  In terms of the ambient generators $J_(A B)$ of $frak(s o)(d + 1, 1)$ from @p4-nls-def-conformal-alg, the quadratic Casimir $cal(C)_2 := -frac(1, 2) J_(A B) J^(A B)$ equals
  $ cal(C)_2 = D (D - d) - sum_(mu = 1)^d P_mu K_mu + C_2^(frak(s o)(d)), $
  and acts on the entire conformal Verma module $V(Delta, V_ell)$ by the scalar eigenvalue $c_(Delta, ell) := Delta (Delta - d) + ell (ell + d - 2)$.
] <p4-nls-prop-conf-casimir>

#proof[
  Expanding $-frac(1, 2) sum_(A, B) hat(eta)^(A C) hat(eta)^(B D) J_(A B) J_(C D)$ with $hat(eta) = op("diag")(1, dots, 1, +1, -1)$ yields
  $ cal(C)_2 = -frac(1, 2) sum_(mu, nu = 1)^d M_(mu nu)^2 + D^2 + sum_(mu = 1)^d (J_(mu, d + 2)^2 - J_(mu, d + 1)^2). $
  Since $P_mu = J_(mu, d + 1) + J_(mu, d + 2)$ and $K_mu = J_(mu, d + 1) - J_(mu, d + 2)$, we have $J_(mu, d + 2)^2 - J_(mu, d + 1)^2 = -frac(1, 2)(P_mu K_mu + K_mu P_mu)$. Using $sum_mu [K_mu, P_mu] = 2 sum_mu (delta_(mu mu) D - M_(mu mu)) = 2 d D$ gives $cal(C)_2 = D^2 - d D - sum_(mu = 1)^d P_mu K_mu + C_2^(frak(s o)(d))$. Because $cal(C)_2$ lies in the center of $U(frak(s o)(d + 2, CC))$, it commutes with every $P_mu$ and therefore acts on the cyclic Verma module $V(Delta, V_ell)$ by its eigenvalue on any primary state $|cal(O) chevron.r$. Since $K_mu |cal(O) chevron.r = 0$, $D |cal(O) chevron.r = Delta |cal(O) chevron.r$, and $C_2^(frak(s o)(d)) |cal(O) chevron.r = ell (ell + d - 2) |cal(O) chevron.r$ by @p4-nls-lem-sod-casimir, that eigenvalue is $c_(Delta, ell) = Delta (Delta - d) + ell (ell + d - 2)$.
]

#theorem("Dolan\u{2013}Osborn Casimir differential equation")[
  Set $a := -Delta_(1 2) / 2$ and $b := Delta_(3 4) / 2$. Each scalar conformal block $G_(Delta, ell)^(Delta_(1 2), Delta_(3 4))(z, overline(z))$ satisfies the second-order PDE
  $ cal(D)_(a, b) G_(Delta, ell)^(Delta_(1 2), Delta_(3 4))(z, overline(z)) = c_(Delta, ell) G_(Delta, ell)^(Delta_(1 2), Delta_(3 4))(z, overline(z)), $
  where $c_(Delta, ell) = Delta (Delta - d) + ell (ell + d - 2)$ and the *Dolan--Osborn Casimir operator* is
  $
    cal(D)_(a, b) := 2 (D_z^((a, b)) + D_(overline(z))^((a, b)) + (d - 2) frac(z overline(z), z - overline(z)) ((1 - z) partial_z - (1 - overline(z)) partial_(overline(z)))),
  $
  with $D_z^((a, b)) := z^2 (1 - z) partial_z^2 - (a + b + 1) z^2 partial_z - a b z$. Because $c_(Delta, ell)$ is invariant under the *shadow reflection* $Delta |-> d - Delta$, the leading lightcone asymptotic alone does not fix $G_(Delta, ell)$ (e.g., in $d = 4$, $G_(3 / 2, 0) + t G_(5 / 2, 0)$ shares both the Casimir eigenvalue and leading asymptotic because the shadow is subleading); uniqueness holds when one requires the *pure OPE power-series branch* (analytic in $u$ and $1 - v$ up to the prefactor $u^((Delta - ell) / 2)$, with no shadow-branch admixture $u^((d - Delta - ell) / 2)$). For generic parameters ($2 h in.not ZZ_(<= 0)$, with identity and shortening thresholds obtained as smooth limits), $d = 2$ and $d = 4$ blocks solve in closed form via $k_(2 h)(z) := z^h {}_2 F_1(h + a, h + b; 2 h; z)$:
  $
    G_(Delta, ell)^((d = 2))(z, overline(z)) &= (1 + delta_(ell, 0))^(-1) (k_(Delta + ell)(z) k_(Delta - ell)(overline(z)) + k_(Delta + ell)(overline(z)) k_(Delta - ell)(z)), \
    G_(Delta, ell)^((d = 4))(z, overline(z)) &= frac(z overline(z), z - overline(z)) (k_(Delta + ell)(z) k_(Delta - ell - 2)(overline(z)) - k_(Delta + ell)(overline(z)) k_(Delta - ell - 2)(z)),
  $
  where in $d = 2$ an individual global block of signed spin carries the single factorized product $k_(2 h)(z) k_(2 overline(h))(overline(z))$ and the symmetrized formula pairs $plus.minus ell$ in a parity-invariant theory.
] <p4-nls-thm-dolan-osborn>

#proof-sketch[
  Consider the partial four-point amplitude $W_(cal(O)) := chevron.l 0 | phi_4(x_4) phi_3(x_3) cal(P)_(Delta, ell) phi_2(x_2) phi_1(x_1) | 0 chevron.r$. By @p4-nls-prop-conf-casimir, inserting $cal(C)_2$ next to $cal(P)_(Delta, ell)$ multiplies $W_(cal(O))$ by $c_(Delta, ell)$. Commuting each generator $J_(A B)$ to the right past $phi_2(x_2) phi_1(x_1)$ and using $J_(A B) |0 chevron.r = 0$ replaces $cal(C)_2$ by the differential operator $-frac(1, 2)(cal(L)_1 + cal(L)_2)^2$ acting on $(x_1, x_2)$, where $cal(L)_i$ is the differential realization of $frak(s o)(d + 1, 1)$ on a scalar primary of dimension $Delta_i$. Conjugating by the kinematic prefactor and restricting to the conformal frame $(0, z, e_1, infinity)$ produces $cal(D)_(a, b)$ in $(z, overline(z))$ (a direct coordinate computation carried out in Dolan--Osborn 2004).
  As a direct check on the leading OPE behavior $z^alpha overline(z)^beta$ with $alpha = (Delta - ell) / 2$, $beta = (Delta + ell) / 2$ for $0 < z << overline(z) << 1$, we have $z overline(z) / (z - overline(z)) = -z (1 + O(z / overline(z)))$, giving leading eigenvalue $2 (alpha (alpha - 1) + beta (beta - 1) - (d - 2) alpha) = c_(Delta, ell)$. For $d = 2$, the cross-term vanishes and $D_z^((a, b)) k_(2 h)(z) = h (h - 1) k_(2 h)(z)$ (Exercise @p4-nls-exer-blocks); for $d = 4$, conjugating $cal(D)_(a, b)$ by $z overline(z) / (z - overline(z))$ decouples $z$ and $overline(z)$ as $2 (D_z^((a, b)) + D_(overline(z))^((a, b)) - 2)$, giving eigenvalue $2 (h_1(h_1 - 1) + h_2(h_2 - 1) - 2) = Delta (Delta - 4) + ell (ell + 2)$ at $h_1 = (Delta + ell) / 2$, $h_2 = (Delta - ell - 2) / 2$.
]

For four *identical* unit-normalized real scalar primaries $phi$ of dimension $Delta_phi$ (so $chevron.l phi(x_1) phi(x_2) chevron.r = x_(1 2)^(-2 Delta_phi)$), the prefactor simplifies to $x_(1 2)^(-2 Delta_phi) x_(3 4)^(-2 Delta_phi) g(u, v)$, unitarity ensures nonnegative block weights $|lambda_(phi phi cal(O))|^2 >= 0$ in an orthonormal primary basis (equivalently $lambda_(phi phi cal(O))^2 >= 0$ in a real Hermitian primary basis), and $x_1 <-> x_2$ symmetry restricts exchanged spins to even $ell in 2 NN$. Associativity of the OPE---comparing the $s$-channel $(1 2) -> (3 4)$ against the $t$-channel $(1 4) -> (2 3)$ obtained by swapping $x_1 <-> x_3$---yields the *conformal bootstrap*.

#proposition("Conformal bootstrap crossing equation and linear-functional exclusion")[
  For four identical unit-normalized real scalar primaries $phi$ of dimension $Delta_phi$ in a unitary CFT, the four-point function $g(u, v) = 1 + sum_(cal(O) != bold(1)) |lambda_(phi phi cal(O))|^2 G_(Delta, ell)(u, v)$ satisfies the *crossing symmetry equation* $v^(Delta_phi) g(u, v) = u^(Delta_phi) g(v, u)$, equivalently the *conformal bootstrap sum rule*
  $
    (v^(Delta_phi) - u^(Delta_phi)) + sum_(cal(O) != bold(1)) |lambda_(phi phi cal(O))|^2 F_(Delta, ell)^(Delta_phi)(u, v) &= 0, \
    F_(Delta, ell)^(Delta_phi)(u, v) &:= v^(Delta_phi) G_(Delta, ell)(u, v) - u^(Delta_phi) G_(Delta, ell)(v, u).
  $
  Consequently, if a linear functional $alpha$ that is *continuous* in the topology of locally uniform convergence on the analytic OPE domain around $z = overline(z) = 1 / 2$ (for example, any finite linear combination of derivatives $partial_z^m partial_(overline(z))^n|_(z = overline(z) = 1 / 2)$) satisfies $alpha(v^(Delta_phi) - u^(Delta_phi)) = 1$ and $alpha(F_(Delta, ell)^(Delta_phi)) >= 0$ for all $(Delta, ell)$ in a putative non-identity spectrum $cal(S)$, then no unitary CFT can have spectrum contained in $cal(S)$.
] <p4-nls-prop-bootstrap>

#proof[
  Exchanging $x_1 <-> x_3$ leaves $chevron.l phi(x_1) phi(x_2) phi(x_3) phi(x_4) chevron.r$ invariant, swaps $u <-> v$, and replaces the prefactor $x_(1 2)^(-2 Delta_phi) x_(3 4)^(-2 Delta_phi)$ by $x_(2 3)^(-2 Delta_phi) x_(1 4)^(-2 Delta_phi) = (u / v)^(Delta_phi) x_(1 2)^(-2 Delta_phi) x_(3 4)^(-2 Delta_phi)$. Cancelling $x_(1 2)^(-2 Delta_phi) x_(3 4)^(-2 Delta_phi)$ gives $g(u, v) = (u / v)^(Delta_phi) g(v, u)$, i.e., $v^(Delta_phi) g(u, v) = u^(Delta_phi) g(v, u)$. Separating the identity block $G_(0, 0) = 1$ (with unit coefficient from the unit-normalized two-point function) yields the sum rule. Because the conformal block expansion converges uniformly on compact neighborhoods of $z = overline(z) = 1 / 2$ and $alpha$ is continuous in this topology, applying $alpha$ termwise is justified and yields $1 + sum_(cal(O) != bold(1)) |lambda_(phi phi cal(O))|^2 alpha(F_(Delta, ell)^(Delta_phi)) = 0$, impossible since every $|lambda_(phi phi cal(O))|^2 >= 0$ and every $alpha(F_(Delta, ell)^(Delta_phi)) >= 0$.
]

#key-idea[
  Positivity of $|lambda_(phi phi cal(O))|^2$ converts the infinite-dimensional crossing constraint of @p4-nls-prop-bootstrap into a finite-dimensional *convex feasibility problem* (implemented via semidefinite programming over derivative functionals $partial_z^m partial_(overline(z))^n|_(z = overline(z) = 1 / 2)$). Combining @p4-nls-thm-unitarity-bounds with mixed-correlator crossing equations isolates tiny allowed "islands" in $(Delta_sigma, Delta_epsilon)$ space, yielding the sharpest known determination of the $3$D Ising critical exponents without any Lagrangian or perturbation theory.
] <p4-nls-key-bootstrap>

== Lie Superalgebras, Supertraces, Kac's Classification, and BPS Shortening <p4-nls-sec-superalgebras>

Supersymmetry unites bosonic and fermionic degrees of freedom by replacing ordinary Lie algebras with $ZZ_2$-graded *Lie superalgebras*, where commutators between two odd (fermionic) generators become *anticommutators*.

#definition("Super vector spaces and Lie superalgebras")[
  A *super vector space* over $KK in {RR, CC}$ is a $ZZ_2$-graded vector space $V = V_(overline(0)) plus.o V_(overline(1))$; homogeneous elements $v in V_a$ have *parity* $|v| = a in ZZ_2 = {0, 1}$ (*even* if $a = 0$, *odd* if $a = 1$), and $op("sdim") V := (dim V_(overline(0)) | dim V_(overline(1)))$. A *Lie superalgebra* is a super vector space $frak(g) = frak(g)_(overline(0)) plus.o frak(g)_(overline(1))$ equipped with a bilinear *superbracket* $[dot, dot] : frak(g) times frak(g) -> frak(g)$ preserving the $ZZ_2$-grading ($[frak(g)_a, frak(g)_b] subset.eq frak(g)_(a + b)$) and satisfying, for all homogeneous $X, Y, Z in frak(g)$:
  + *(Graded antisymmetry)* $[X, Y] = -(-1)^(|X| |Y|) [Y, X]$;
  + *(Super-Jacobi identity)*
    $ (-1)^(|X| |Z|) [X, [Y, Z]] + (-1)^(|Y| |X|) [Y, [Z, X]] + (-1)^(|Z| |Y|) [Z, [X, Y]] = 0, $
    equivalently $[X, [Y, Z]] = [[X, Y], Z] + (-1)^(|X| |Y|) [Y, [X, Z]]$.
  In particular, $frak(g)_(overline(0))$ is an ordinary Lie algebra, $frak(g)_(overline(1))$ is a $frak(g)_(overline(0))$-module, and on odd elements $[X, Y] = [Y, X]$ is symmetric. For $V = KK^(m | n) := KK^m plus.o KK^n$, $frak(g l)(m | n) := op("End")(V)$ with supercommutator $[A, B] := A B - (-1)^(|A| |B|) B A$ is the *general linear Lie superalgebra*.
] <p4-nls-def-superalg>

To pass from $frak(g l)(m | n)$ to special linear superalgebras and supergroup determinants, ordinary trace and determinant must incorporate the $ZZ_2$-grading signs---echoing the McKean--Singer supertrace of #part-ref(<p9-ih-thm-mckean-singer>, [Part IX, Extended Note 7]).

#definition("Supertrace and Berezinian")[
  Write $M in op("End")(KK^(m | n))$ in $(m | n)$-block form $M = mat(A, B; C, D)$. Its *supertrace* is $op("str")(M) := op("tr")(A) - op("tr")(D)$. More generally, let $Lambda = Lambda_(overline(0)) plus.o Lambda_(overline(1))$ be a finite-dimensional commutative superalgebra (e.g., a Grassmann algebra over $KK$). An *even* supermatrix $M = mat(A, B; C, D) in op("GL")(m | n; Lambda)$ has invertible even blocks $A in op("GL")(m, Lambda_(overline(0)))$, $D in op("GL")(n, Lambda_(overline(0)))$ and odd off-diagonal blocks $B, C$ with entries in $Lambda_(overline(1))$. Its *Berezinian* (or *superdeterminant*) is
  $ op("Ber")(M) := det(A - B D^(-1) C) det(D)^(-1) in Lambda_(overline(0))^times. $
] <p4-nls-def-str-ber>

#proposition("Invariance of supertrace and multiplicativity of the Berezinian")[
  + For all homogeneous $X, Y in frak(g l)(m | n)$, $op("str")([X, Y]) = 0$.
  + For every $M = mat(A, B; C, D) in op("GL")(m | n; Lambda)$, the alternative Schur-complement formula holds: $op("Ber")(M) = det(A) det(D - C A^(-1) B)^(-1)$.
  + The Berezinian is a group homomorphism: $op("Ber")(M_1 M_2) = op("Ber")(M_1) op("Ber")(M_2)$ for all $M_1, M_2 in op("GL")(m | n; Lambda)$, and $op("Ber")(exp(X)) = exp(op("str")(X))$ for every even supermatrix $X$ over $Lambda$.
] <p4-nls-prop-str-ber>

#proof[
  *(1)* If $X, Y$ are both even, $op("str")([X, Y]) = op("tr")([A, A']) - op("tr")([D, D']) = 0$; if one is even and one is odd, $[X, Y]$ has zero diagonal blocks, so $op("str")([X, Y]) = 0$. If both are odd, $X = mat(0, B; C, 0)$ and $Y = mat(0, B'; C', 0)$ give $[X, Y] = X Y + Y X = mat(B C' + B' C, 0; 0, C B' + C' B)$, whose supertrace $op("tr")(B C' + B' C) - op("tr")(C B' + C' B)$ vanishes by cyclicity of $op("tr")$.
  *(2)* Let $X$ ($m times n$) and $Y$ ($n times m$) have entries in $Lambda_(overline(1))$, hence in the nilpotent ideal $J := Lambda_(overline(1)) plus.o Lambda_(overline(1))^2$ generated by $Lambda_(overline(1))$. Because odd entries anticommute, moving the leftmost factor $X$ past the remaining $2 k - 1$ odd factors in $op("tr")((X Y)^k)$ introduces the Koszul sign $(-1)^(2 k - 1) = -1$, so $op("tr")((X Y)^k) = -op("tr")((Y X)^k)$ for every $k >= 1$. Since $X Y$ and $Y X$ have entries in $J$ and are therefore nilpotent, the terminating logarithm series yields
  $ log det(I_m - X Y) = -sum_(k >= 1) frac(1, k) op("tr")((X Y)^k) = +sum_(k >= 1) frac(1, k) op("tr")((Y X)^k) = -log det(I_n - Y X), $
  hence $det(I_m - X Y) = det(I_n - Y X)^(-1)$. Setting $X = A^(-1) B$ and $Y = D^(-1) C$ gives
  $
    op("Ber")_1(M) &:= det(A - B D^(-1) C) det(D)^(-1) = det(A) det(I_m - X Y) det(D)^(-1) \
    &= det(A) det(I_n - Y X)^(-1) det(D)^(-1) = det(A) det(D - C A^(-1) B)^(-1) =: op("Ber")_2(M).
  $
  *(3)* Any $M in op("GL")(m | n; Lambda)$ admits the block UDL factorization
  $ M = mat(I_m, B D^(-1); 0, I_n) mat(A - B D^(-1) C, 0; 0, D) mat(I_m, 0; D^(-1) C, I_n). $
  Left-multiplying any $M' in op("GL")(m | n; Lambda)$ by an upper-unipotent matrix $U_+ = mat(I_m, P; 0, I_n)$ replaces $(A', B', C', D')$ by $(A' + P C', B' + P D', C', D')$, leaving $A' - B' (D')^(-1) C'$ invariant, so $op("Ber")_1(U_+ M') = op("Ber")_1(M')$. Symmetrically, left-multiplying by a lower-unipotent matrix $U_- = mat(I_m, 0; Q, I_n)$ leaves $D' - C' (A')^(-1) B'$ invariant, so $op("Ber")_2(U_- M') = op("Ber")_2(M')$. Left-multiplying by a block-diagonal $T = op("diag")(A_0, D_0)$ multiplies $op("Ber")_1$ by $det(A_0) det(D_0)^(-1) = op("Ber")(T)$. Since $op("Ber")_1 = op("Ber")_2 = op("Ber")$, factoring $M_1 = U_+ T U_-$ immediately gives $op("Ber")(M_1 M_2) = op("Ber")(M_1) op("Ber")(M_2)$. Finally, for even $X = mat(a, b; c, d)$, the $1$-parameter homomorphism $t |-> op("Ber")(exp(t X))$ satisfies $(d / d t)|_(t = 0) op("Ber")(I + t X + O(t^2)) = op("tr")(a) - op("tr")(d) = op("str")(X)$ (as $t^2 b c = O(t^2)$), so $op("Ber")(exp(X)) = exp(op("str")(X))$.
]

#definition("Basic classical Lie superalgebras and psu(2, 2 | 4)")[
  + *Special linear:* $frak(s l)(m | n) := {X in frak(g l)(m | n) : op("str")(X) = 0}$. For $m != n$ ($m, n >= 1$), $frak(s l)(m | n)$ is simple (denoted $A(m - 1, n - 1)$). For $m = n >= 2$, the identity $I_(n | n) = op("diag")(I_n, I_n)$ satisfies $op("str")(I_(n | n)) = n - n = 0$ and spans a $1$-dimensional center; the simple quotient is $frak(p s l)(n | n) := frak(s l)(n | n) / CC I_(n | n)$ (denoted $A(n - 1, n - 1)$).
  + *Orthosymplectic:* $frak(o s p)(m | 2 n)$ consists of $X in frak(g l)(m | 2 n)$ preserving a nondegenerate even supersymmetric bilinear form $B$ (symmetric on $CC^m$, skew-symmetric on $CC^(2 n)$), i.e., $B(X u, v) + (-1)^(|X| |u|) B(u, X v) = 0$. Its even part is $frak(s o)(m) plus.o frak(s p)(2 n)$ and its odd part is $CC^m times.o CC^(2 n)$.
  + *4D $cal(N) = 4$ superconformal algebra:* $frak(p s u)(2, 2 | 4)$ is the real form of $frak(p s l)(4 | 4)$ whose even subalgebra is $frak(s u)(2, 2) plus.o frak(s u)(4) tilde.equiv frak(s o)(4, 2) plus.o frak(s o)(6)$ (the $4$D conformal algebra times $R$-symmetry) and whose $32$-dimensional odd part consists of $16$ Poincar#("\u{00E9}") supercharges $Q^a_alpha, overline(Q)_(a dot(alpha))$ and $16$ conformal supercharges $S_(a alpha), overline(S)^a_(dot(alpha))$ ($a = 1, dots, 4$). It is the exact symmetry algebra of $4$D $cal(N) = 4$ super Yang--Mills theory and $op("AdS")_5 times S^5$ superstrings.
] <p4-nls-def-basic-classical>

#theorem("Kac's classification of finite-dimensional simple Lie superalgebras")[
  Every finite-dimensional simple complex Lie superalgebra $frak(g) = frak(g)_(overline(0)) plus.o frak(g)_(overline(1))$ with $frak(g)_(overline(1)) != 0$ belongs to one of three disjoint classes:
  + *Basic classical* ($frak(g)_(overline(1))$ completely reducible over $frak(g)_(overline(0))$ and $frak(g)$ admits a nondegenerate even invariant supersymmetric bilinear form): the four infinite series $A(m, n)$ ($frak(s l)(m + 1 | n + 1)$ for $m != n$, $frak(p s l)(n + 1 | n + 1)$ for $m = n >= 1$), $B(m, n) = frak(o s p)(2 m + 1 | 2 n)$ ($m >= 0, n >= 1$), $C(n) = frak(o s p)(2 | 2 n - 2)$ ($n >= 2$), $D(m, n) = frak(o s p)(2 m | 2 n)$ ($m >= 2, n >= 1$); plus two sporadic exceptionals $F(4)$ (sdim $24 | 16$) and $G(3)$ (sdim $17 | 14$) and the continuous $1$-parameter family $D(2, 1; alpha)$ ($alpha in CC without {0, -1}$, sdim $9 | 8$).
  + *Strange classical* (classical but lacking a nondegenerate even invariant form): the two series $P(n) := [frak(p e)(n + 1), frak(p e)(n + 1)]$ ($n >= 2$, the simple derived subalgebra of the periplectic superalgebra $frak(p e)(n + 1)$ preserving a nondegenerate odd symmetric bilinear form on $CC^(n + 1 | n + 1)$) and $Q(n) := [frak(q)(n + 1), frak(q)(n + 1)] / CC I_(n + 1 | n + 1)$ ($n >= 2$, the simple subquotient of the queer superalgebra $frak(q)(n + 1)$ commuting with an odd involution on $CC^(n + 1 | n + 1)$), both with even part $frak(s l)(n + 1)$.
  + *Cartan type* (non-classical, $frak(g)_(overline(1))$ not completely reducible over $frak(g)_(overline(0))$): the four families $W(n)$ ($n >= 3$, derivations of the Grassmann algebra $Lambda(n)$), $S(n)$ ($n >= 3$), $tilde(S)(2 n)$ ($n >= 2$), and $H(n)$ ($n >= 5$; the low-rank case $H(4) tilde.equiv frak(p s l)(2 | 2)$ is already basic classical).
] <p4-nls-thm-kac-class>

#proof-sketch[
  Kac (1977) splits the classification according to whether $frak(g)_(overline(0))$ acts completely reducibly on $frak(g)_(overline(1))$. In the non-classical case, Weisfeiler filtrations associate a transitive $ZZ$-graded Lie superalgebra whose classification reduces to Cartan-type superalgebras of vector fields on odd affine space. In the classical case, $frak(g)_(overline(0))$ is reductive; when $frak(g)$ carries a nondegenerate even invariant bilinear form, the root system relative to a Cartan subalgebra $frak(h) subset.eq frak(g)_(overline(0))$ is encoded by generalized Cartan matrices (allowing zero diagonal entries for *isotropic* odd simple roots) and classified by generalized Dynkin diagrams, yielding $A, B, C, D, F(4), G(3), D(2, 1; alpha)$. Unlike semisimple Lie algebras, the super Killing form $B_s(X, Y) := op("str")(op("ad")_X op("ad")_Y)$ vanishes identically on $frak(p s l)(n | n)$, $frak(o s p)(2 n + 2 | 2 n)$, and $D(2, 1; alpha)$, even though each still admits a nondegenerate invariant form (Exercise @p4-nls-exer-superalg).
]

#data-table(
  columns: (1.5fr, 1.7fr, 1.6fr, 1.2fr),
  header: ([Superalgebra], [Even part $frak(g)_(overline(0))$], [Odd part $frak(g)_(overline(1))$], [Killing $B_s$]),
  (
    ([$frak(s l)(m | n)$ ($m != n$)], [$frak(s l)(m) plus.o frak(s l)(n) plus.o CC$], [$(m, overline(n)) plus.o (overline(m), n)$], [Nondegenerate]),
    ([$frak(p s l)(n | n)$ ($n >= 2$)], [$frak(s l)(n) plus.o frak(s l)(n)$], [$(n, overline(n)) plus.o (overline(n), n)$], [Zero]),
    ([$frak(o s p)(m | 2 n)$], [$frak(s o)(m) plus.o frak(s p)(2 n)$], [$CC^m times.o CC^(2 n)$], [Zero iff $m = 2 n + 2$]),
    ([$F(4)$], [$frak(s o)(7) plus.o frak(s l)(2)$], [$op("Spin")_7 times.o CC^2$], [Nondegenerate]),
    ([$G(3)$], [$frak(g)_2 plus.o frak(s l)(2)$], [$CC^7 times.o CC^2$], [Nondegenerate]),
    ([$D(2, 1; alpha)$], [$frak(s l)(2)^(plus.o 3)$], [$CC^2 times.o CC^2 times.o CC^2$], [Zero]),
  ),
)

The representation theory of basic classical Lie superalgebras differs dramatically from the bosonic case: Weyl's complete reducibility theorem *fails* for every basic classical Lie superalgebra except $frak(o s p)(1 | 2 n)$, and the indefinite invariant form $(dot, dot)$ on $frak(h)^*$ creates *isotropic odd roots* $beta in Delta_(overline(1))$ with $(beta, beta) = 0$. For Type I basic classical superalgebras ($frak(s l)(m | n)$, $frak(p s l)(n | n)$, $C(n)$), which admit a consistent $ZZ$-grading $frak(g) = frak(g)_(-1) plus.o frak(g)_0 plus.o frak(g)_(+1)$ with $frak(g)_(overline(0)) = frak(g)_0$ and $frak(g)_(overline(1)) = frak(g)_(-1) plus.o frak(g)_(+1)$, every finite-dimensional irreducible $frak(g)_0$-module $V^0(Lambda)$ of highest weight $Lambda$ (extended trivially to $frak(g)_(+1)$) induces a finite-dimensional *Kac module*
$ K(Lambda) := U(frak(g)) times.o_(U(frak(g)_0 plus.o frak(g)_(+1))) V^0(Lambda) tilde.equiv Lambda^bullet (frak(g)_(-1)) times.o V^0(Lambda), $
of dimension $2^(dim frak(g)_(-1)) dim V^0(Lambda)$, with a unique irreducible quotient $L(Lambda)$.

#theorem("Kac's typicality criterion")[
  Let $frak(g)$ be a Type I basic classical Lie superalgebra with Weyl supervector $rho := rho_(overline(0)) - rho_(overline(1)) = frac(1, 2) sum_(alpha in Delta_(overline(0))^+) alpha - frac(1, 2) sum_(beta in Delta_(overline(1))^+) beta$. The Kac module $K(Lambda)$ is irreducible---in which case $Lambda$ and $L(Lambda) = K(Lambda)$ are called *typical*---if and only if
  $ (Lambda + rho, beta) != 0 quad text("for every positive isotropic odd root ") beta in Delta_(overline(1))^+. $
  Otherwise $Lambda$ is *atypical*, and $L(Lambda)$ is a strict (*short*) quotient of $K(Lambda)$.
] <p4-nls-thm-typicality>

#proof-sketch[
  By the PBW theorem for $K(Lambda) tilde.equiv Lambda^bullet (frak(g)_(-1)) times.o V^0(Lambda)$, every nonzero submodule $M subset.eq K(Lambda)$ intersects the exterior-top space $Lambda^(top)(frak(g)_(-1)) times.o V^0(Lambda)$ nontrivially (multiplying a nonzero element of minimal $frak(g)_(-1)$-degree by the remaining negative odd root vectors pushes it into top degree). Let $u_- in U(frak(g)_(-1))$ and $u_+ in U(frak(g)_(+1))$ be products of all negative and positive odd root vectors, respectively. On $V^0(Lambda)$, the top-to-bottom operator $u_+ u_-$ acts as a $frak(g)_0$-equivariant scalar $c(Lambda)$ (whose determinant on $V^0(Lambda)$ is $c(Lambda)^(dim V^0(Lambda))$); Kac (1978) shows that up to a nonzero constant $c(Lambda) = product_(beta in Delta_(overline(1))^+) (Lambda + rho, beta)$. Since $K(Lambda)$ is generated by $V^0(Lambda)$, $K(Lambda)$ is irreducible iff $u_+(Lambda^(top)(frak(g)_(-1)) times.o V^0(Lambda)) != 0$, i.e., iff $c(Lambda) != 0$. When $c(Lambda) = 0$, the submodule generated by $Lambda^(top)(frak(g)_(-1)) times.o V^0(Lambda)$ (and the maximal proper submodule containing it, which in general---as in $frak(p s l)(2 | 2)$---need not be generated by a single singular vector) is nonzero and proper.
]

We exhibit this phenomenon explicitly in the smallest Type I superalgebra with non-abelian even part.

#proposition("Explicit typicality and multiplet shortening in sl(2 | 1)")[
  Let $frak(g) = frak(s l)(2 | 1)$ with even Cartan generators $h := E_(1 1) - E_(2 2)$, $B := E_(1 1) + E_(2 2) + 2 E_(3 3)$, positive even root $E_(1 2)$, positive odd roots $E_(1 3), E_(2 3) in frak(g)_(+1)$, and negative odd roots $E_(3 1), E_(3 2) in frak(g)_(-1)$. Let $v_+$ be a highest-weight vector of the Kac module $K(j, b)$ with $h v_+ = 2 j v_+$ ($j in frac(1, 2) NN$) and $B v_+ = 2 b v_+$ ($b in CC$), of dimension $4 (2 j + 1) = 8 j + 4$.
  + The odd descendant $E_(3 2) v_+$ is a singular vector (annihilated by $E_(1 2), E_(1 3), E_(2 3)$) if and only if $b = j$.
  + For $j > 0$, the vector $w := (2 j E_(3 1) + E_(3 2) E_(2 1)) v_+$ is a singular vector if and only if $b = -(j + 1)$; for $j = 0$, the degree-$2$ odd descendant $E_(3 1) E_(3 2) v_+$ is singular if and only if $b = -1$.
  + These two hyperplanes coincide precisely with Kac's atypicality locus $(Lambda + rho, beta_2) = b - j = 0$ and $(Lambda + rho, beta_1) = b + j + 1 = 0$. At $b = j$ ($j >= 1 / 2$), the atypical irreducible quotient $L(j, j)$ shortens from dimension $8 j + 4$ to $4 j + 1$; at $j = b = 0$, $E_(3 2) v_+$ alone generates all positive odd degrees (leaving $L(0, 0) = CC$ of dimension $1$ instead of $4$), whereas at $j = 0, b = -1$, quotienting by $CC E_(3 1) E_(3 2) v_+$ yields $dim L(0, -1) = 3$.
] <p4-nls-prop-sl21-shortening>

#proof[
  Direct matrix supercommutators give $[E_(1 3), E_(3 1)] = E_(1 1) + E_(3 3) = frac(1, 2)(B + h)$, $[E_(2 3), E_(3 2)] = E_(2 2) + E_(3 3) = frac(1, 2)(B - h)$, $[E_(1 3), E_(3 2)] = E_(1 2)$, $[E_(2 3), E_(3 1)] = E_(2 1)$, $[E_(1 2), E_(3 2)] = 0$, $[E_(1 2), E_(3 1)] = -E_(3 2)$, $[E_(1 3), E_(2 1)] = -E_(2 3)$, and $[E_(2 3), E_(2 1)] = 0$.
  *(1)* Since $E_(1 2) v_+ = E_(1 3) v_+ = E_(2 3) v_+ = 0$, we have $E_(1 2)(E_(3 2) v_+) = 0$, $E_(1 3)(E_(3 2) v_+) = E_(1 2) v_+ = 0$, and $E_(2 3)(E_(3 2) v_+) = [E_(2 3), E_(3 2)] v_+ = frac(1, 2)(B - h) v_+ = (b - j) v_+$. Thus $E_(3 2) v_+$ is singular iff $b = j$.
  *(2)* For $w = (2 j E_(3 1) + E_(3 2) E_(2 1)) v_+$ ($j > 0$), we compute:
  $
    E_(1 2) w &= 2 j (-E_(3 2)) v_+ + E_(3 2) [E_(1 2), E_(2 1)] v_+ = (-2 j + 2 j) E_(3 2) v_+ = 0, \
    E_(2 3) w &= 2 j E_(2 1) v_+ + frac(1, 2)(B - h) E_(2 1) v_+ = (b + j + 1) E_(2 1) v_+, \
    E_(1 3) w &= 2 j dot.c frac(1, 2)(B + h) v_+ + E_(1 2) E_(2 1) v_+ = 2 j (b + j + 1) v_+.
  $
  Since $j > 0$, $E_(2 1) v_+ != 0$ and $2 j != 0$, so $w$ is singular iff $b = -(j + 1)$. For $j = 0$ ($E_(2 1) v_+ = 0$, $h v_+ = 0$), the degree-$2$ vector $E_(3 1) E_(3 2) v_+$ obeys $E_(1 2)(E_(3 1) E_(3 2) v_+) = -E_(3 2)^2 v_+ = 0$, $E_(1 3)(E_(3 1) E_(3 2) v_+) = frac(1, 2)(B + h) E_(3 2) v_+ = (b + 1) E_(3 2) v_+$, and $E_(2 3)(E_(3 1) E_(3 2) v_+) = E_(2 1) E_(3 2) v_+ - E_(3 1) frac(1, 2)(B - h) v_+ = -(b + 1) E_(3 1) v_+$, so it is singular iff $b = -1$.
  *(3)* Under the invariant form $op("str")(X Y)$ on diagonal weights $(epsilon_1, epsilon_2, delta_1)$ with $(epsilon_i, epsilon_j) = delta_(i j)$ and $(delta_1, delta_1) = -1$, the positive roots are $alpha = epsilon_1 - epsilon_2$, $beta_1 = epsilon_1 - delta_1$, $beta_2 = epsilon_2 - delta_1$, giving $rho = rho_(overline(0)) - rho_(overline(1)) = -epsilon_2 + delta_1 = -beta_2$. Since $(Lambda, beta_2) = b - j$ and $(Lambda, beta_1) = b + j$, while $(rho, beta_2) = 0$ and $(rho, beta_1) = 1$, we obtain $(Lambda + rho, beta_2) = b - j$ and $(Lambda + rho, beta_1) = b + j + 1$. At $b = j$ ($j >= 1 / 2$), $[h, E_(3 2)] = E_(3 2)$ gives $E_(3 2) v_+$ spin $j + 1 / 2$; the proper submodule it generates carries the $frak(s l)(2)$-multiplets of spins $j + 1 / 2$ and $j$ (total dimension $(2 j + 2) + (2 j + 1) = 4 j + 3$), leaving the short quotient $L(j, j)$ of dimension $(8 j + 4) - (4 j + 3) = 4 j + 1$. At $j = b = 0$, note that $E_(3 1) v_+$ is *not* singular (since $E_(1 2) E_(3 1) v_+ = -E_(3 2) v_+ != 0$); instead, the single singular vector $E_(3 2) v_+$ generates the entire $3$-dimensional positive odd-degree subspace via $E_(2 1)(E_(3 2) v_+) = -E_(3 1) v_+$ and $E_(3 1)(E_(3 2) v_+)$, leaving $dim L(0, 0) = 1$. At $j = 0, b = -1$, $CC E_(3 1) E_(3 2) v_+$ is a $1$-dimensional submodule, leaving $dim L(0, -1) = 3$.
]

#remark("BPS multiplet shortening in superconformal field theories")[
  In a unitary superconformal field theory---such as $4$D $cal(N) = 4$ super Yang--Mills governed by $frak(p s u)(2, 2 | 4)$---radial quantization pairs Poincar#("\u{00E9}") supercharges $Q$ with conformal supercharges $S = Q^dagger$. On a superconformal primary state $|cal(O) chevron.r$ ($S |cal(O) chevron.r = 0$, $K_mu |cal(O) chevron.r = 0$), unitarity requires $||Q |cal(O) chevron.r||^2 = chevron.l cal(O) | {S, Q} | cal(O) chevron.r >= 0$, yielding *BPS unitarity bounds* $Delta >= Delta_("BPS")(R, ell)$ in terms of $R$-symmetry and Lorentz quantum numbers. Saturation $Delta = Delta_("BPS")$ occurs precisely when a subset of supercharges annihilates $|cal(O) chevron.r$---the physical incarnation of Kac's atypicality condition $(Lambda + rho, beta) = 0$. Because the resulting *short (BPS) multiplet* contains strictly fewer states than a generic *long (typical) multiplet*, its scaling dimension $Delta$ cannot vary continuously with the gauge coupling unless several short multiplets recombine at threshold into a long multiplet. For instance, the $1 / 2$-BPS chiral primaries $op("tr")(Phi^((i_1) dots.c Phi^(i_k)))$ in $frak(p s u)(2, 2 | 4)$ saturate $Delta = k$ exactly at all couplings, providing the protected spectrum matched to Kaluza--Klein supergravity modes on $op("AdS")_5 times S^5$.
] <p4-nls-rem-bps>

#reference-note[
  Noncompact semisimple structure, Iwasawa decompositions, Harish-Chandra modules, and $op("SL")(2, RR)$ follow A. W. Knapp, *Representation Theory of Semisimple Groups* (Princeton, 1986), N. R. Wallach, *Real Reductive Groups I*, and V. Bargmann, "Irreducible unitary representations of the Lorentz group," *Ann. of Math.* 48 (1947), 568--640. Conformal unitarity bounds, Casimir equations, and the bootstrap follow F. A. Dolan and H. Osborn, *Nucl. Phys. B* 678 (2004), 491--507, D. Simmons-Duffin, *TASI Lectures on the Conformal Bootstrap* (2016), and D. Poland, S. Rychkov, and A. Vichi, *Rev. Mod. Phys.* 91 (2019), 015002. Lie superalgebras and typicality follow V. G. Kac, "Lie superalgebras," *Adv. Math.* 26 (1977), 8--96, V. G. Kac, "Representations of classical Lie superalgebras," *LNM* 676 (1978), I. M. Musson, *Lie Superalgebras and Enveloping Algebras* (AMS GSM 131), and V. S. Varadarajan, *Supersymmetry for Mathematicians* (AMS CLN 11).
] <p4-nls-ref-note>

== Exercises <p4-nls-sec-exercises>

#exercise("Explicit Iwasawa decomposition of SL(2, R)")[
  For an arbitrary matrix $g = mat(a, b; c, d) in op("SL")(2, RR)$, compute explicit formulas for $theta in RR / 2 pi ZZ$, $y > 0$, and $x in RR$ such that
  $ g = k(theta) a(y) n(x) := mat(cos theta, sin theta; -sin theta, cos theta) mat(y^(1 / 2), 0; 0, y^(-1 / 2)) mat(1, x; 0, 1) in K A N. $
  Under the M#("\u{00F6}")bius action of $op("SL")(2, RR)$ on the upper half-plane $HH = {z in CC : op("Im") z > 0}$, compute $g dot.c i = k(theta) dot.c (x y + i y)$ and $g^(-1) dot.c i = -x + i / y$. Passing to the opposite Iwasawa order $g = n(x') a(y') k(theta') in N A K$ (by taking inverses), verify that $g dot.c i = x' + i y'$, identifying $G / K tilde.equiv HH$.
] <p4-nls-exer-iwasawa-sl2>

#exercise("Discrete series of SL(2, R) on weighted Bergman spaces")[
  For integer $k >= 2$, let $A_k^2(HH)$ be the Hilbert space of holomorphic functions $f$ on the upper half-plane $HH$ with finite norm $||f||_k^2 := integral.double_HH |f(x + i y)|^2 y^(k - 2) d x d y < infinity$. Define the left action of $g = mat(a, b; c, d) in op("SL")(2, RR)$ by
  $ (pi_k(g) f)(z) := (-c z + a)^(-k) f(frac(d z - b, -c z + a)). $
  Verify that $pi_k$ is a unitary representation of $op("SL")(2, RR)$ on $A_k^2(HH)$ (using the Jacobian of $z |-> g^(-1) dot.c z$ and transformation of $op("Im") z$). Compute the differential action of the Cayley generators $H, E, F$, and show that $f_0(z) := (z + i)^(-k) in A_k^2(HH)$ satisfies $H f_0 = -k f_0$ and $E f_0 = 0$, thereby realizing the highest-weight discrete series $D_k^-$.
] <p4-nls-exer-discrete-bergman>

#exercise("Hypergeometric verification of 2D and 4D conformal blocks")[
  + Assuming generic parameters $2 h in.not ZZ_(<= 0)$, substitute $k_(2 h)(z) = z^h F(z)$ with $F(z) = {}_2 F_1(h + a, h + b; 2 h; z)$ into $D_z^((a, b)) := z^2 (1 - z) partial_z^2 - (a + b + 1) z^2 partial_z - a b z$, and use Euler's hypergeometric differential equation to prove $D_z^((a, b)) k_(2 h)(z) = h (h - 1) k_(2 h)(z)$.
  + Verify directly that for $d = 4$, setting $G(z, overline(z)) = frac(z overline(z), z - overline(z)) u(z) v(overline(z))$ with $D_z^((a, b)) u = lambda_1 u$ and $D_(overline(z))^((a, b)) v = lambda_2 v$ satisfies $cal(D)_(a, b) G = (2 lambda_1 + 2 lambda_2 - 4) G$, and deduce the $d = 4$ formula in @p4-nls-thm-dolan-osborn.
] <p4-nls-exer-blocks>

#exercise("Vanishing Killing superform of sl(n | n) and psl(n | n)")[
  Define the *Killing superform* of a finite-dimensional Lie superalgebra $frak(g)$ by $B_s(X, Y) := op("str")(op("ad")_X op("ad")_Y)$.
  + Using the super-Jacobi identity, prove that $B_s$ is even, supersymmetric ($B_s(X, Y) = (-1)^(|X| |Y|) B_s(Y, X)$), and invariant: $B_s([X, Y], Z) = B_s(X, [Y, Z])$.
  + Prove the super-Killing identity $kappa_(frak(g l)(m | n))(X, Y) = 2 (m - n) op("str")(X Y) - 2 op("str")(X) op("str")(Y)$ on $frak(g l)(m | n)$ (either directly via $op("End")(CC^(m | n)) tilde.equiv CC^(m | n) times.o (CC^(m | n))^*$, or on diagonal matrices combined with $op("Ad")$-invariance and uniqueness of invariant forms on $frak(s l)(m | n)$ for $(m, n) != (1, 1)$). Restricting to the codimension-$1$ ideal $frak(s l)(m | n)$, deduce $B_s(X, Y) = 2 (m - n) op("str")(X Y)$ for all $X, Y in frak(s l)(m | n)$ (including $frak(s l)(1 | 1)$). Conclude that $B_s equiv 0$ on $frak(s l)(n | n)$ and $frak(p s l)(n | n)$, whereas $(X, Y) |-> op("str")(X Y)$ descends to a nondegenerate even invariant supersymmetric bilinear form on $frak(p s l)(n | n)$ for every $n >= 2$.
] <p4-nls-exer-superalg>

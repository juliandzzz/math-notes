#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, recall, key-idea, proof, proof-sketch, reference-note, solution, lean-source
#import "/notes/parts/05-topology-homology/lib.typ": reading-guide
#import "/notes/common/tables.typ": comparison-table
#import "/notes/common/lean.typ": lean-snippet

= Lie-Group Representations and Further Lie Theory <p5-note-lie-reps>

#part-ref(<co4-unit-representation>, [Part IV's representation-theory chapter]) develops finite-group representation theory and $op("sl")(2)$, and @co4-unit-lie
introduces Lie groups and Lie algebras. Differentiating at the identity turns smooth finite-dimensional representations
of a connected Lie group $G$ into representations of its Lie algebra $op(frak(g))$---an equivalence when $G$ is simply
connected, whereas failure of simple connectedness obstructs descent along covers such as $op("SU")(2) -> op("SO")(3)$.
Passing through the universal enveloping algebra $U(op(frak(g)))$ and Weyl's unitary trick establishes complete
reducibility for compact groups and semisimple Lie algebras; the closing root-system classification is stated without
proof.
== Reading Guide <co4-xe-sec-guide>
#reading-guide((
([Representations of Lie groups; intertwiners; matrix coefficients], [LNLG #("\u{00A7}")3.3, #("\u{00A7}")35.3], [@co4-xe-sec-reps]), ([The
exponential map], [LNLG #("\u{00A7}")5.3 (Thm. 5.16)], [@co4-xe-sec-exp]), ([Representations of Lie algebras; the correspondence],
[LNLG #("\u{00A7}")8.1, #("\u{00A7}")9.1 (Cor. 9.2)], [@co4-xe-sec-correspondence]), ([Universal enveloping algebra and PBW], [LNLG #("\u{00A7}")10.1,
#("\u{00A7}")11.1], [@co4-xe-sec-ug]), ([Complete reducibility; Weyl's unitary trick], [LNLG #("\u{00A7}")35.2, #("\u{00A7}")16.2],
[@co4-xe-sec-compact]), ([$op("SU")(2)$ and the $op("SO")(3)$ cover], [LNLG #("\u{00A7}")9.4, #("\u{00A7}")2.6 (Ex. 2.13)],
[@co4-xe-sec-su2]), ([Root systems and highest weight theory], [LNLG #("\u{00A7}")19.1, #("\u{00A7}")20.2, #("\u{00A7}")24.3, #("\u{00A7}")25.3],
[@co4-xe-sec-roots]), ))
== Smooth Representations and Matrix Coefficients <co4-xe-sec-reps>
#recall("Representation of a Lie group")[
By #part-ref(<co4-u5-def-representation>, [Part IV's group-representation definition]), #part-ref(<co4-u5-def-intertwiner>, [Part IV's intertwiner definition]), and #part-ref(<co4-u5-def-constructions>, [Part IV's representation constructions]), a group representation on a vector space $V$ is a group homomorphism $pi : G -> op("GL")(V)$, and an _intertwiner_ $A : V -> W$ is a linear map satisfying $A pi_V (g) = pi_W (g) A$ for all $g in G$. We use finite-dimensional representations: smooth on real Lie groups, with $V$ real or complex, and holomorphic on complex Lie groups, with $V$ complex. Equivalently, the linear action map $G times V -> V$ has the corresponding regularity. In each case the representations form a category $op("Rep")(G)$ closed under duals, tensor products, subrepresentations, and quotients. A complex representation with a positive definite $G$-invariant Hermitian form is *unitary*; the real inner-product counterpart is *orthogonal*.
] <co4-xe-def-rep>
#recall("Irreducible, completely reducible, and Schur's lemma")[
Recall #part-ref(<co4-u5-def-irreducible>, [Part IV's definition of subrepresentation, irreducibility, and indecomposability]), #part-ref(<co4-u5-def-semisimple>, [Part IV's definition of complete reducibility]), and Schur's lemma (#part-ref(<co4-u5-prop-schur>, [general form]) and #part-ref(<co4-u5-cor-schur-scalar>, [algebraically closed scalar form])). For finite-dimensional representations in $op("Rep")(G)$, every $G$-invariant linear subspace is automatically closed and regular as a subrepresentation, and every $G$-equivariant linear map is regular, so all four notions and Schur's lemma hold verbatim---in particular, over $CC$, every intertwiner between irreducibles is zero or an isomorphism and $op("End")_G (V) = CC$.
] <co4-xe-def-irreducible>
#remark("Topological and infinite-dimensional conventions")[
Unlike finite-dimensional representations, infinite-dimensional topological or Hilbert-space representations (such as the unitary action on $L^2 (G)$ in @co4-xe-thm-matrix-orthogonality) define irreducibility using *closed* $G$-invariant subspaces, and Schur's lemma requires restricting to *bounded* intertwiners.
] <co4-xe-rem-topological-irreducible>
#example("Basic representations")[
The trivial representation $pi(g) = 1$; the standard representation of $op("GL")(V)$ on $V$; and the adjoint
representation $op("Ad") : G -> op("GL")(op(frak(g)))$: when $G$ is connected, its subrepresentations are the ideals of
$op(frak(g))$, so $op("Ad")$ is irreducible if and only if $op(frak(g))$ is simple or one-dimensional (for disconnected $G$,
a simple or one-dimensional $op(frak(g))$ still makes $op("Ad")$ irreducible, whereas the converse requires excluding
non-identity components that mix proper ideals of $op(frak(g))$). The dual is $V^*$
with $pi_(V^*)(g) = pi(g^(-1))^T$.
] <co4-xe-ex-basic-reps>
#definition("Matrix coefficients")[
For a representation $pi$ and $v in V$, $xi in V^*$, the _matrix coefficient_ is $c_(v, xi)(g) = lr(chevron.l  pi(g) v, xi  chevron.r)$; in a
basis of $V$ these are the entries of $pi(g)$.
] <co4-xe-def-matrix-coefficients>
#proposition("Smoothness of matrix coefficients")[
Every matrix coefficient of a representation of a Lie group is smooth (real analytic when $G$ is).
] <co4-xe-prop-matrix-smooth>
#proof[
The map $g |-> pi(g)$ is smooth by definition of a homomorphism of Lie groups, evaluation $op("GL")(V) times V -> V$
is smooth as a restriction of a bilinear map, and pairing with $xi$ is linear and continuous; a composite of smooth
maps is smooth. For a real-analytic Lie group, the identity $pi(exp x) = exp(dif pi_1(x))$ also shows analyticity in local exponential coordinates at the identity; translations give analyticity elsewhere.
] <co4-xe-proof-matrix-smooth>
#theorem("Orthogonality of matrix coefficients")[
Let $G$ be compact with normalized Haar measure $dif g$. Fix a set $cal(S)$ of pairwise
inequivalent finite-dimensional irreducible complex unitary representations of $G$, and choose one orthonormal
basis for each $V in cal(S)$. For $V, W in cal(S)$,
$ integral_G c^V_(i j)(g) overline(c^W_(k l)(g)) dif g = delta_(V W) frac(delta_(i k) delta_(j l), dim V), $
where $delta_(V W)=1$ if $V=W$ as chosen representatives and $0$ otherwise; hence the functions $sqrt(dim V) c^V_(i j)$ ($V in cal(S)$, $1 <= i, j <= dim V$) are orthonormal in complex $L^2(G)$.
If moreover $cal(S)$ is a complete set of representatives---containing one representative from *every* isomorphism class of irreducible complex unitary representations of $G$ (retaining only a proper subset, such as just the trivial representation on $G = S^1$, spans only a proper closed subspace such as the constant functions)---then the functions $sqrt(dim V) c^V_(i j)$ for $V in cal(S)$ and $1 <= i, j <= dim V$ form an orthonormal basis of complex $L^2(G)$ by the Peter--Weyl theorem.
] <co4-xe-thm-matrix-orthogonality>
Taking traces ($i = j$ and $k = l$) recovers the compact-group character orthogonality generalizing #part-ref(<co4-u5-thm-orthogonality>, [Part IV's finite-group character orthogonality theorem]), while the full entrywise statement and $L^2 (G)$ completeness belong to the Peter--Weyl theorem (LNLG #("\u{00A7}")35.3).
== The Exponential Map <co4-xe-sec-exp>
#recall("Properties of the exponential map")[
For a real Lie group $G$ with Lie algebra $op(frak(g)) = T_1 G$, @co4-u6-thm-exp-core proves that $exp : op(frak(g)) -> G$ is smooth with $exp(0) = 1$, $exp'(0) = op("id")$, and maps an open neighborhood of $0$ diffeomorphically onto an open neighborhood of $1$; moreover $exp((s+t)x) = exp(s x) exp(t x)$ for $s, t in RR$, $delta(exp(x)) = exp(dif delta_1 (x))$ for every Lie-group morphism $delta : G -> K$, and naturality applied to conjugation (@co4-u6-def-adjoint) yields $g exp(x) g^(-1) = exp(op("Ad")_g x)$. Over $KK = CC$, the same properties hold in the holomorphic category: for a complex Lie group $G$, $exp : op(frak(g)) -> G$ is holomorphic (regular), a local biholomorphism near $0$, satisfies $exp((s+t)x) = exp(s x) exp(t x)$ for all $s, t in CC$, and commutes with complex Lie-group morphisms and conjugation.
] <co4-xe-thm-exp>
#remark("Complex Lie groups and holomorphic regularity")[
Core (@co4-u6-thm-exp-core) constructs $exp$ for real Lie groups by applying #part-ref(<de-ode-thm-smooth-dependence>, [Part VIII's smooth-dependence theorem]) to the left-invariant ODE $dot(gamma)(t) = gamma(t) x$, $gamma(0) = 1$. When $G$ is a complex Lie group ($KK = CC$), left multiplication is holomorphic and the corresponding complex-analytic ODE has unique solutions depending holomorphically on $(t, x) in CC times op(frak(g))$ (LNLG #("\u{00A7}")5.3, Theorem 5.16), making $exp$ holomorphic rather than merely real-smooth.
] <co4-xe-rem-exp-complex>
== Lie Algebra Representations and the Correspondence <co4-xe-sec-correspondence>
#definition("Representation of a Lie algebra")[
A _representation_ of a Lie algebra $op(frak(g))$ over $KK$ is a $KK$-vector space $V$ with a homomorphism of Lie algebras
$rho : op(frak(g)) -> op(frak(g) frak(l))(V)$. A _morphism_ $A : V -> W$ is linear with
$ forall x in op(frak(g)), \
  A rho_V (x) = rho_W (x) A. $
The
category $op("Rep")(op(frak(g)))$ is $KK$-linear and abelian.
] <co4-xe-def-alg-rep>
#theorem("Differentiation and integration")[
Let $G$ be a Lie group with Lie algebra $op(frak(g))$, and consider the finite-dimensional representation categories with matching coefficient fields. For smooth complex representations of a real $G$, the Lie algebra acts by complex-linear endomorphisms via a real-linear Lie algebra map, equivalently by a complex representation of the complexification of $op(frak(g))$. For holomorphic representations of a complex $G$, the Lie algebra map is complex-linear.
(i) Differentiating at the identity gives a functor $op("Rep")(G) ->
op("Rep")(op(frak(g)))$. (ii) If $G$ is connected, it is fully faithful. (iii) If $G$ is connected and simply connected,
it is an equivalence: every finite-dimensional $op(frak(g))$-representation integrates uniquely to $G$.
] <co4-xe-thm-correspondence>
#proof-sketch[
(i) For $pi : G -> op("GL")(V)$ set $rho = dif pi_1$; @co4-u6-thm-lie-functor shows that $G |-> op("Lie")(G)$ is functorial, so intertwiners differentiate to intertwiners. (ii) If $A rho_V = rho_W A$, the maps $g |-> A pi_V (g)$ and $g |-> pi_W (g) A$ agree on $exp(op(frak(g)))$, which generates the connected group $G$ (extending the faithfulness of the Lie functor noted in @co4-u6-sec-lie-functor to intertwiners between arbitrary representations). (iii) For $rho : op(frak(g)) -> op(frak(g) frak(l))(V)$ over $RR$, @co4-u6-thm-integration with $H = op("GL")(V)$ yields a unique Lie-group homomorphism $G -> op("GL")(V)$ with derivative $rho$ (for complex Lie groups $KK = CC$, LNLG Proposition 8.13 and Theorem 8.1 supply the holomorphic integration $op("Hom")(G, K) tilde.eq op("Hom")(op("Lie")(G), op("Lie")(K))$ with $K = op("GL")(V)$); combining this object-level bijection with full faithfulness from (ii) gives the equivalence of categories $op("Rep")(G) tilde.eq op("Rep")(op(frak(g)))$.
] <co4-xe-proof-correspondence>
== The Universal Enveloping Algebra and PBW <co4-xe-sec-ug>
#definition("Universal enveloping algebra")[
Let $T op(frak(g)) = plus.o.big_(n >= 0) op(frak(g))^(times.o n)$ be the tensor algebra. The _universal enveloping algebra_ is $U(op(frak(g))) =
T op(frak(g)) \/ I$, where $I$ is the two-sided ideal generated by $x times.o y - y times.o x - [x, y]$ for $x, y in op(frak(g))$. Its
universal property is expressed by
$
  op("Hom")_(op("Alg"))(U(op(frak(g))), A) tilde.eq op("Hom")_(op("Lie"))(op(frak(g)), A).
$
Every Lie algebra map $op(frak(g)) -> A$ into an associative algebra extends uniquely to $U(op(frak(g)))$.
] <co4-xe-def-ug>
#theorem("Poincar\u{00E9}-Birkhoff-Witt")[
Filter $U(op(frak(g)))$ by the images of $plus.o.big_(n <= m) op(frak(g))^(times.o n)$. Then the natural map $op("Sym")(op(frak(g))) -> op("gr")
U(op(frak(g)))$ is an isomorphism of graded algebras. Equivalently, for an ordered basis $x_1, dots, x_r$ of $op(frak(g))$,
the ordered monomials $x_1^(n_1) dots x_r^(n_r)$ form a basis of $U(op(frak(g)))$; in particular $op(frak(g)) -> U(op(frak(g)))$
is injective.
] <co4-xe-thm-pbw>
#proof-sketch[
The associated graded algebra is commutative because $[F_i, F_j] subset.eq F_(i+j-1)$, so symmetrization is a
surjective algebra map $op("Sym")(op(frak(g))) -> op("gr") U(op(frak(g)))$; surjectivity is the statement that ordered
monomials span. Injectivity is the substance: one exhibits a $op(frak(g))$-module structure on $op("Sym")(op(frak(g)))$ for
which the ordered monomials act linearly independently, or applies the diamond lemma. LNLG #("\u{00A7}")11.2 gives the full
argument.
] <co4-xe-proof-pbw>
By the universal property of $U(op(frak(g)))$, a representation of $op(frak(g))$ is equivalent to a left $U(op(frak(g)))$-module,
while PBW ensures that $op(frak(g))$ embeds faithfully into $U(op(frak(g)))$ with an explicit ordered-monomial basis; by
Schur's lemma, central elements of $U(op(frak(g)))$ such as the Casimir element act by scalars on finite-dimensional
complex irreducibles.
== Complete Reducibility and Weyl's Unitary Trick <co4-xe-sec-compact>
#theorem("Weyl's unitary trick")[
Let $G$ be a compact Lie group and $V$ a finite-dimensional complex representation. Then $V$ carries a $G$-invariant
positive definite Hermitian form, and every finite-dimensional complex representation of $G$ is completely reducible.
] <co4-xe-thm-unitary-trick>
#proof[
A compact Lie group is unimodular, so it has a bi-invariant Haar measure, normalized to a probability measure $dif g$
(LNLG Proposition 35.4). Fix a positive definite Hermitian $B$ and average:
$ B_(op("av"))(v, w) = integral_G B(pi(g) v, pi(g) w) dif g. $
This is Hermitian, positive definite and invariant, since Haar measure is:
$ B_(op("av"))(pi(h)v, pi(h)w) = integral_G B(pi(g h)v, pi(g h)w) dif g = B_(op("av"))(v, w). $
The orthogonal complement of a
subrepresentation is then invariant, so $V = W plus.o W^perp$, and induction on $op("dim") V$ finishes. Averaging a real inner product gives the same conclusion for real representations.
] <co4-xe-proof-unitary-trick>
This Haar-averaging argument is the compact-Lie-group analytic counterpart of #part-ref(<co4-u5-thm-maschke>, [Part IV's Maschke's theorem]), which averages projections $(1 slash |G|) sum_(g in G) pi(g) P pi(g)^(-1)$ over a finite group in coprime characteristic; here Haar integration over compact $G$ replaces the finite sum and additionally supplies a $G$-invariant unitary inner product.
#theorem("Complete reducibility for semisimple Lie algebras")[
Let $op(frak(g))$ be a finite-dimensional semisimple Lie algebra over a field of characteristic $0$.
Then every finite-dimensional representation of $op(frak(g))$ is completely reducible.
] <co4-xe-thm-complete-reducible>
#proof-sketch[
A short exact sequence $0 -> U -> V -> W -> 0$ splits when $op("Ext")^1 (W, U) = H^1 (op(frak(g)), op("Hom")(W, U))$
vanishes, and $H^1 (op(frak(g)), E) = 0$ for every finite-dimensional $E$ (LNLG Theorem 16.3).
For a nontrivial irreducible $E$, regard $H^1$ as extensions of the trivial module by $E$: the Casimir
acts by a nonzero scalar on $E$ and by zero on the trivial quotient, so its kernel splits that extension.
For trivial coefficients, $H^1$ vanishes because $[op(frak(g)), op(frak(g))] = op(frak(g))$. The cohomology
exact sequence extends vanishing to arbitrary finite-dimensional $E$. LNLG #("\u{00A7}")16.2--16.3 gives the details.
] <co4-xe-proof-complete-reducible>
For compact connected $G$ the unitary trick makes $op("Rep")(G)$ semisimple; if $G$ is also simply connected, the
correspondence identifies its smooth complex representations with representations of its complexified Lie algebra.
For instance, the fiber bundles $op("SU")(n-1) -> op("SU")(n) -> S^(2n-1)$ for $n >= 2$ and induction from the
one-point group $op("SU")(1)$ show that $op("SU")(n)$ is simply connected. Complexifying $op(frak(s) frak(u))(n)$ gives
$op(frak(s) frak(l))(n, CC)$, so the unitary trick supplies the analytic proof of complete reducibility for this Lie
algebra (LNLG #("\u{00A7}")35.2). Without simple connectivity the identification can fail: $op("SO")(3)$ is not simply
connected, and some $op(frak(s) frak(o))(3)$-representations do not integrate to it.
== Representations of $op("SU")(2)$ and the Double Cover of $op("SO")(3)$ <co4-xe-sec-su2>
#theorem("Irreducible representations of sl2 and SU(2)")[
Let $e, f, h$ be the standard basis of $op(frak(s) frak(l))(2, CC)$, with $[e, f] = h$, $[h, e] = 2e$, $[h, f] = -2f$. For each integer $n >= 0$, let $V_n$ be the homogeneous polynomials of degree $n$ on $CC^2$, with the Lie algebra action obtained by differentiating the inverse change of variables on polynomials. Then $op("dim") V_n = n+1$, $V_n$ is
irreducible, $h$ acts diagonalizably with eigenvalues $n, n-2, dots, -n$, and $e, f$ act nilpotently. Every
irreducible finite-dimensional $op(frak(s) frak(l))(2, CC)$-representation is isomorphic to exactly one $V_n$, and every
finite-dimensional representation is a direct sum of the $V_n$.
] <co4-xe-thm-su2-irreps>
#reference-note[
LNLG #("\u{00A7}")9.4 proves all four assertions (Theorem 9.16) by the highest-weight argument: a vector $v$ with $h v = n v$ and
$e v = 0$ generates $V_n$, the $op("sl")_2$-relations show $f^(n+1) v = 0$, and $v, f v, dots, f^n v$ span an
irreducible submodule. Since $op("su")(2)$ is a real form of $op(frak(s) frak(l))(2, CC)$ and $op("SU")(2)$ is simply connected (@co4-u6-thm-double-cover),
complexification and the correspondence (@co4-xe-thm-correspondence) identify the irreducible smooth complex representations of $op("SU")(2)$ with the $V_n$ for integers $n >= 0$, as recalled in @co4-u6-sec-su2.
]
The maximal torus is
$
  T = \{ op("diag")(e^(i theta), e^(-i theta)) : theta in RR \}.
$
It acts on $V_n$ by the weights $n, n-2, dots, -n$, so its character is
$ chi_n (theta) = sum_(k=0)^n e^(i(n-2k)theta) = frac(sin((n+1)theta), sin theta), $
with the quotient extended continuously at $theta = m pi$, where its value is $(n+1)(-1)^(m n)$. This is the $op("SU")(2)$ case of the Weyl character formula (LNLG Theorem 25.4). Characters separate complex representations, so the $V_n$ are pairwise non-isomorphic.
#recall("Which SU(2)-representations descend to SO(3)")[
By @co4-u6-thm-double-cover and @co4-u6-thm-descend, the double cover $pi : op("SU")(2) -> op("SO")(3)$ is the universal covering with kernel $\{ plus.minus I \}$ and $pi_1 (op("SO")(3)) tilde.equiv ZZ slash 2 ZZ$; a finite-dimensional representation $rho : op("SU")(2) -> op("GL")(V)$ factors through $pi$ if and only if $rho(-I) = op("id")_V$, and on the irreducible $V_n$ of dimension $n + 1$, $-I$ acts as $(-1)^n$. Hence the irreducible complex representations of $op("SO")(3)$ are precisely the $V_(2m)$ of complex dimension $2m + 1$.
] <co4-xe-prop-so3>
#remark("Projective representations and the weight criterion")[
For odd $n = 2m + 1$, $-I$ acts on the even-dimensional irreducible $V_(2m+1)$ as $-op("id") in Z(op("GL")(V_(2m+1)))$, so $V_(2m+1)$ descends to a *projective* (spin) representation $op("SO")(3) -> op("PGL")(V_(2m+1))$ rather than an honest linear representation of $op("SO")(3)$. From the $op(frak(s) frak(l))(2, CC)$ highest-weight description (@co4-xe-thm-su2-irreps), $-I = exp(pi i h)$ lies in the maximal torus $T$ and acts via $rho(-I) = exp(pi i dif rho_1 (h))$ (extending $dif rho_1$ $CC$-linearly to $op(frak(s) frak(l))(2, CC)$); since $dif rho_1 (h)$ has eigenvalues $n, n - 2, dots, -n equiv n (mod 2)$, this recovers $rho(-I) = (-1)^n op("id")$. Realizing $op("SU")(2) -> op("SO")(3)$ by conjugation on trace-zero $2 times 2$ Hermitian matrices gives the same universal covering (LNLG Example 2.13).
] <co4-xe-rem-so3-projective>
== Root Systems and Highest Weight Theory: A Map <co4-xe-sec-roots>
#theorem("Highest weight classification")[
Let $op(frak(g))$ be a finite-dimensional semisimple Lie algebra over $CC$, $op(frak(h))$ a Cartan subalgebra, $R subset.eq op(frak(h))^*$ the root system and $P
subset.eq op(frak(h))^*$ the weight lattice, with $P_+$ the dominant integral weights. Then the finite-dimensional
irreducible $op(frak(g))$-representations are classified, up to isomorphism, by $P_+$: each $lambda in P_+$ determines one
irreducible $L_lambda$, and these exhaust the irreducibles. Its character is given by the Weyl character formula.
] <co4-xe-thm-highest-weight>
#reference-note[
The root decomposition is $op(frak(g)) = op(frak(h)) plus.o plus.o.big_(alpha in R) op(frak(g))_alpha$ with $op(frak(g))_alpha = \{ x : [h, x] =
alpha(h) x " for all " h in op(frak(h)) \}$, and $R$ is a reduced abstract root system in the sense of LNLG Definition
19.1 (see #("\u{00A7}")17.2, Theorem 19.3); weights are joint eigenvalues of $op(frak(h))$ and the lattice $P$ is described in #("\u{00A7}")20.2.
The classification is LNLG Theorem 24.17: for $lambda in op(frak(h))^*$ one forms the Verma module $M_lambda = U(op(frak(g)))
times.o_(U(op(frak(h)) plus.o op(frak(n))_+)) CC_lambda$, proves a unique irreducible quotient $L_lambda$ (Proposition 24.12), and shows
$L_lambda$ is finite dimensional exactly when $lambda in P_+$. The character formula is LNLG Theorem 25.4; nothing
here is proved.
]
The rank-one case is the previous section: $op(frak(g)) = op(frak(s) frak(l))(2, CC)$, $op(frak(h)) = CC h$, $R = \{ plus.minus alpha \}$ with
$alpha(h) = 2$, $P = ZZ dot (alpha \/ 2)$ and $P_+ = \{ 0, alpha \/ 2, alpha, dots \}$. The weight $lambda = n (alpha \/ 2)$
corresponds to $V_n$, with character $chi_n (theta)$ as computed above, including its values at $theta in pi ZZ$.
#part-ref(<co4-unit-representation>, [Part IV's representation-theory chapter]) builds the same theory for finite groups, where complete reducibility is Maschke's theorem;
#note-ref(<p5-note-categorical>, [Part V's Extended Note "Further Categorical Interpretations"]) reads $op("Rep")(G)$ as a functor category.

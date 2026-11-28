#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note, lean-source
#import "/notes/parts/09-differential-geometry/lib.typ": reading-guide
#import "/notes/common/references.typ": part-ref
#import "/notes/common/tables.typ": comparison-table
#import "/notes/common/lean.typ": lean-snippet

= Lie Groups and Lie Algebras <co4-unit-lie>

Many of the central spaces of geometry and physics---the circle $S^1$, invertible matrices $op("GL")_n (RR)$, and three-dimensional rotations $op("SO")(3)$---are simultaneously smooth manifolds (Chapter 1) and groups (Part IV). Group multiplication on a curved manifold is nonlinear, yet in a small neighborhood of the identity every smooth group operation looks, to first order, like vector addition; in exponential coordinates the quadratic correction is half the Lie bracket.

How do we differentiate a smooth group structure at the identity to turn group homomorphisms into linear algebra, and what global topological data---connectedness and fundamental groups---does that infinitesimal linearization inevitably forget?

#prerequisites[
  - *Formal Part IX Chapter 1:* Smooth manifolds, charts, regular-value submanifolds, differentials, tangent spaces, and the Lie bracket of vector fields with naturality (@dg-def-atlas, @dg-thm-regular-value, @dg-def-tangent, @dg-def-lie-bracket, @dg-prop-lie-bracket).
  - *Formal algebra, topology, and ODEs (Parts IV, V, VIII):* Groups, homomorphisms, normal subgroups, and finite-dimensional representations from Part IV (#part-ref(<co3-unit-groups>, [Algebraic Structures and Homomorphisms]), #part-ref(<co4-unit-representation>, [Representation Theory])); connectedness, fundamental groups, and covering spaces from Part V (#part-ref(<co4-unit-topology>, [Topological Invariants and the Fundamental Group])); local existence, uniqueness, and smooth dependence for ODEs from Part VIII (#part-ref(<de-ode-picard-lindelof>, [Picard--Lindel#("\u{00F6}")f]), #part-ref(<de-ode-thm-smooth-dependence>, [smooth dependence])).
  - *Informal intuition (for motivation only):* Matrix exponentials $e^(t A) = sum_(k=0)^oo (t^k A^k) / (k!)$ and rotations in $RR^3$ by an axis and angle guide the definitions without entering Core proofs.
]

#reading-guide((
  (
    [Lie groups and left-invariant vector fields],
    [Lee, *Introduction to Smooth Manifolds*, 2nd ed., Ch. 7, pp. 150--173; Hall, *Lie Groups, Lie Algebras, and Representations*, Ch. 1],
    [@co4-u6-sec-lie],
  ),
  (
    [Exponential map and adjoint representation],
    [Lee, Ch. 20, pp. 518--538; Hall, Chs. 2--3; Etingof, *18.745: Lie Groups and Lie Algebras, I* (LNLG), #("\u{00A7}")5.3],
    [@co4-u6-sec-adjoint],
  ),
  (
    [The Lie functor and integration theorem],
    [Lee, Ch. 20; Etingof (LNLG), #("\u{00A7}")8.1],
    [@co4-u6-sec-lie-functor],
  ),
  (
    [$op("SU")(2)$, $op("SO")(3)$, and spin representations],
    [Hall, Ch. 1; Etingof (LNLG), #("\u{00A7}")#("\u{00A7}")2.5--2.6],
    [@co4-u6-sec-su2],
  ),
))

== Smooth manifolds and Lie groups <co4-u6-sec-lie>

A Lie group equips a smooth manifold from @dg-ch01-sec-charts with a group law compatible with its differential structure, so that the tangent spaces and differentials of @dg-ch01-sec-tangent act directly on left translation, conjugation, and group homomorphisms.

#definition("Lie group")[
  A *Lie group* is a smooth manifold $G$ with a group structure such that
  multiplication $m : G times G -> G$ and inversion $i : G -> G$ are smooth; a
  *homomorphism of Lie groups* is a smooth group homomorphism:
  $
    (m, i "are" C^oo) &<=> ((g, h) |-> g h^(-1) : G times G -> G "is" C^oo), \
    phi : G -> H "is a Lie-group hom." &<=> phi "is" C^oo "and" \
      &quad forall g, h in G, quad phi(g h) = phi(g) phi(h).
  $
] <co4-u6-def-lie-group>

Requiring $G$ to be a smooth manifold automatically imposes Hausdorffness and second countability (so $G$ has at most countably many connected components). Note that discrete countable groups such as $ZZ$ or $ZZ slash 2 ZZ$ are $0$-dimensional Lie groups, whereas the rational numbers $QQ$ with the subspace topology of $RR$ are *not* a Lie group (not locally Euclidean).

#example("The classical Lie groups")[
  The general linear group $op("GL")_n (RR)$, the open subset of $M_n (RR) tilde.equiv RR^(n^2)$ where $det A != 0$, is a Lie group because matrix multiplication is polynomial and Cramer's rule makes inversion rational with nonzero denominator. Applying @dg-thm-regular-value yields key closed Lie subgroups:
  - $op("SL")_n (RR) = {A in op("GL")_n (RR) : det A = 1}$ (regular value $1$ of $det$, dimension $n^2 - 1$);
  - $op("O")(n) = {A in op("GL")_n (RR) : A^T A = I}$ (regular value $I$ of $A |-> A^T A$ into symmetric matrices, dimension $n(n - 1) / 2$), and its identity component $op("SO")(n) = op("O")(n) inter op("SL")_n (RR)$;
  - the complex matrix groups $op("U")(n)$ and $op("SU")(n)$, as well as the circle $S^1 subset CC^times$ and $(RR, +)$.
] <co4-u6-ex-classical>

Because left translation $L_g : G -> G$, $L_g (h) = g h$, is a diffeomorphism for every $g in G$ (with smooth inverse $L_(g^(-1))$), the geometry of $G$ near any point looks identical to its geometry near the identity $e$. We exploit this symmetry to spread tangent vectors $X_e in T_e G$ across all of $G$.

#recall("Lie bracket of vector fields and naturality")[
  By @dg-def-lie-bracket and @dg-prop-lie-bracket, the Lie bracket $[X, Y] = X Y - Y X$ makes smooth vector fields $frak(X)(G)$ a Lie algebra, and whenever a smooth map $f : G -> H$ relates $X, Y$ to $X', Y'$ ($dif f_p (X_p) = X'_(f(p))$), it also relates $[X, Y]$ to $[X', Y']$.
]

#definition("Lie algebra of a Lie group")[
  Let $G$ be a Lie group and $op(frak(g)) = T_e G$. A vector field $X$ on $G$ is
  *left-invariant* if
  $
    forall g in G, quad X_g = (d L_g)_e (X_e).
  $
  Left-invariant vector fields are uniquely determined by their value at $e$ (and are smooth because $X_g = dif m_((g, e))(0, X_e)$ varies smoothly with $g$),
  so the vector space $frak(X)^L (G)$ of left-invariant fields is linearly isomorphic to $op(frak(g))$. If $X, Y in frak(X)^L (G)$, then $X$ and $Y$ are $L_g$-related to themselves for every $g in G$, so by @dg-prop-lie-bracket the bracket $[X, Y]$ is also $L_g$-related to itself---hence left-invariant. The induced bracket $[X_e, Y_e] := [X, Y]_e$ makes $op(frak(g))$ a finite-dimensional real Lie algebra, the *Lie algebra of $G$*, denoted $op("Lie")(G)$.
] <co4-u6-def-lie-algebra>

For a matrix Lie group $G subset.eq op("GL")_n (RR)$, the embedding identifies $op(frak(g))$ with a subspace of $M_n (RR)$. Differentiating the ambient linear map $B |-> A B$ and restricting to $T_I G$ gives the left-invariant fields $X^L_A = A X$; applying $X^L (Y^L f) - Y^L (X^L f)$ to matrix coordinate functions $f(A) = A_(i j)$ shows that the Lie bracket is simply the matrix commutator $[X, Y] = X Y - Y X$.

#example("The Lie algebras of the circle and the line")[
  Both $op("Lie")(S^1)$ and $op("Lie")(RR)$ are one-dimensional abelian Lie
  algebras, hence isomorphic: skew-symmetry $[X, X] = 0$ forces the bracket to vanish on any one-dimensional space.
  Yet $S^1$ and $RR$ are not isomorphic Lie groups, since $S^1$ is compact and
  $RR$ is not (and $pi_1 (S^1) tilde.equiv ZZ$, whereas $pi_1 (RR) = 1$). The Lie algebra therefore does not determine the global Lie group.
] <co4-u6-ex-r-s1>

== The exponential map and adjoint representation <co4-u6-sec-adjoint>

To pass back from the Lie algebra $op(frak(g)) = T_e G$ to the group $G$ itself, we integrate left-invariant vector fields as autonomous ODEs on $G$.

#recall("Local ODEs and smooth dependence")[
  By #part-ref(<de-ode-picard-lindelof>, [Part VIII's Picard--Lindel#("\u{00F6}")f theorem]) and #part-ref(<de-ode-thm-smooth-dependence>, [smooth-dependence theorem]), a smooth autonomous ODE $dot(gamma)(t) = X_(gamma(t))$ in a coordinate chart admits a unique local solution depending smoothly on the initial value and on any smooth parameters in $X$.
]

#theorem("One-parameter subgroups and the exponential map")[
  Let $G$ be a Lie group with Lie algebra $op(frak(g)) = T_e G$. For every $X in op(frak(g))$, the left-invariant vector field $X^L$ admits a unique maximal integral curve $gamma_X : RR -> G$ with $gamma_X (0) = e$ defined for all $t in RR$. Defining $exp : op(frak(g)) -> G$ by $exp(X) = gamma_X (1)$:
  + $gamma_X (t) = exp(t X)$ and $exp((s + t) X) = exp(s X) exp(t X)$ for all $s, t in RR$ (a *one-parameter subgroup*);
  + $exp$ is smooth, $dif exp_0 = "id"_(op(frak(g)))$, and $exp$ maps an open neighborhood of $0 in op(frak(g))$ diffeomorphically onto an open neighborhood of $e in G$;
  + *(Naturality)* for every Lie-group homomorphism $phi : G -> H$, $phi(exp(X)) = exp(dif phi_e (X))$.
] <co4-u6-thm-exp-core>

*Proof strategy.* Local ODE existence yields $gamma_X$ near $t = 0$. Left-invariance implies that $t |-> gamma_X (s) gamma_X (t)$ solves the same ODE as $t |-> gamma_X (s + t)$, forcing both the homomorphism law and extension to all $t in RR$, while Part VIII smooth dependence and the inverse function theorem establish local diffeomorphism.

#proof[
  Fix $X in op(frak(g))$. In a chart around $e$, local ODE existence gives $epsilon > 0$ and a unique integral curve $gamma_X : (-epsilon, epsilon) -> G$ with $gamma_X (0) = e$ and $dot(gamma)_X (t) = (dif L_(gamma_X (t)))_e (X)$. For any $|s| < epsilon / 2$, left-invariance of $X^L$ implies that $t |-> gamma_X (s) gamma_X (t)$ solves the same ODE with value $gamma_X (s)$ at $t = 0$, matching $t |-> gamma_X (s + t)$ on their common domain by uniqueness. Iterating this left-translation shift extends $gamma_X$ to all of $RR$ with $gamma_X (s + t) = gamma_X (s) gamma_X (t)$. Rescaling $t |-> gamma_X (c t)$ has derivative $c X$ at $t = 0$, so $gamma_(c X)(t) = gamma_X (c t)$ and $gamma_X (t) = exp(t X)$.

  Smoothness of $(t, X) |-> exp(t X)$ near $(0, 0)$ comes from #part-ref(<de-ode-thm-smooth-dependence>, [Part VIII's smooth-dependence theorem]) applied in a chart around $e$ (and extends globally using $exp(X) = exp(X / N)^N$ for large $N$). Evaluating $dif exp_0 (X) = (dif / (dif t))|_(t=0) exp(t X) = X$ gives $dif exp_0 = "id"_(op(frak(g)))$, so @dg-thm-inverse-function makes $exp$ a local diffeomorphism near $0$. Finally, for a homomorphism $phi : G -> H$, the curve $t |-> phi(exp(t X))$ passes through $e_H$ at $t = 0$ with velocity $(dif phi_e)(X)$ and satisfies $(dif / (dif t)) phi(exp(t X)) = dif L_(phi(exp(t X))) (dif phi_e (X))$, so uniqueness gives $phi(exp(t X)) = exp(t dif phi_e (X))$.
]

For a matrix Lie group $G subset.eq op("GL")_n (RR)$, the unique solution to $dot(gamma)(t) = gamma(t) X$, $gamma(0) = I$, is the convergent matrix exponential series $exp(t X) = sum_(k=0)^oo (t^k X^k) / (k!)$. Even on connected groups, however, $exp$ need not be globally injective or surjective.

#example("Exponential map on rotations and failure of surjectivity")[
  On $op("SO")(2)$, $op(frak(s) frak(o))(2)$ is spanned by $J = mat(0, -1; 1, 0)$, and
  $
    exp(t J) = mat(cos t, -sin t; sin t, cos t).
  $
  This map is surjective onto $op("SO")(2)$ yet not injective because $exp(2 pi J) = I$. By contrast, on the noncompact connected group $op("SL")_2 (RR)$, every exponential $exp(X)$ is a square, namely $exp(X / 2)^2$. The matrix $A = mat(-2, 0; 0, -1/2)$ lies in $op("SL")_2 (RR)$ but has no real square root: if $B^2 = A$, then $B$ commutes with $A$ and preserves its two distinct real eigenspaces. Thus $B$ is diagonal in the same basis and cannot square to $A$.
] <co4-u6-ex-exp-sl2>

Conjugation measures how far a Lie group is from being abelian. Differentiating conjugation at the identity produces a canonical linear representation of $G$ on its own Lie algebra.

#definition("Adjoint representation")[
  For $g in G$, conjugation is the Lie-group automorphism $C_g (h) = g h g^(-1)$.
  Its differential at the identity defines
  $
    op("Ad")_g = d(C_g)_e : op("Lie")(G) -> op("Lie")(G).
  $
  Since $C_(g h) = C_g compose C_h$, differentiation yields the smooth homomorphism
  $op("Ad") : G -> op("GL")(op("Lie")(G))$, called the *adjoint representation* of $G$.
] <co4-u6-def-adjoint>

By naturality of the exponential map (@co4-u6-thm-exp-core), $g exp(s Y) g^(-1) = C_g (exp(s Y)) = exp(s op("Ad")_g Y)$. Differentiating $op("Ad")_(exp(t X)) Y$ in $t$ recovers the Lie bracket directly from the group law.

#proposition("Infinitesimal adjoint and exponential formula")[
  The differential of $op("Ad")$ at the identity is the adjoint action of the Lie algebra:
  $
    op("ad")_X (Y) := (dif / (dif t))|_(t=0) op("Ad")_(exp(t X)) Y = [X, Y].
  $
  Consequently,
  $
    op("Ad")_(exp(t X)) = exp(t op("ad")_X).
  $
] <co4-u6-prop-adjoint-bracket>

*Proof strategy.* Evaluate a smooth function $f$ on the three-parameter product $exp(u X) exp(s Y) exp(v X)$. Differentiating in $s$ and then in $t$ along $u = t, v = -t$ reduces the derivative of $op("Ad")_(exp(t X)) Y$ to mixed partial derivatives on $RR^2$, which match the commutator $X^L Y^L f - Y^L X^L f = [X, Y]_e (f)$.

#proof[
  For any $f in C^oo (G)$, define $F : RR^3 -> RR$ by
  $
    F(u, s, v) = f(exp(u X) exp(s Y) exp(v X)).
  $
  Since $s |-> exp(t X) exp(s Y) exp(-t X) = C_(exp(t X))(exp(s Y))$ passes through $e$ at $s = 0$ with velocity $op("Ad")_(exp(t X)) Y$, we have
  $
    partial_s F(t, 0, -t) = (op("Ad")_(exp(t X)) Y)(f).
  $
  Differentiating at $t = 0$ by the multivariable chain rule gives
  $
    (dif / (dif t))|_(t=0) (op("Ad")_(exp(t X)) Y)(f) = partial_u partial_s F(0, 0, 0) - partial_v partial_s F(0, 0, 0).
  $
  Now $s |-> g exp(s Y)$ is the integral curve of $Y^L$ starting at $g$, so $partial_s F(u, 0, 0) = (Y^L f)(exp(u X))$; differentiating in $u$ at $0$ gives $partial_u partial_s F(0, 0, 0) = (X^L (Y^L f))(e)$. Similarly, $partial_v F(0, s, 0) = (X^L f)(exp(s Y))$, so differentiating in $s$ at $0$ gives $partial_s partial_v F(0, 0, 0) = (Y^L (X^L f))(e)$. By equality of mixed partial derivatives (#part-ref(<ra-u03-sec-multivariable>, [Part VI, Chapter 3])), $partial_v partial_s F(0, 0, 0) = partial_s partial_v F(0, 0, 0)$. Subtracting yields
  $
    (dif / (dif t))|_(t=0) (op("Ad")_(exp(t X)) Y)(f) = (X^L Y^L f - Y^L X^L f)(e) = [X, Y](f).
  $
  Since $f$ is arbitrary, $op("ad")_X Y = [X, Y]$. Finally, $A(t) = op("Ad")_(exp(t X))$ satisfies $A(t + s) = A(t) A(s)$ and hence $A'(t) = A(t) A'(0) = A(t) op("ad")_X$ with $A(0) = "id"$; uniqueness for linear matrix ODEs gives $A(t) = exp(t op("ad")_X)$.
]

#example("The adjoint action of a matrix group")[
  For $G = op("GL")_n (RR)$, the Lie algebra is $M_n (RR)$ and
  $op("Ad")_g (Y) = g Y g^(-1)$, so $op("ad")_X (Y) = X Y - Y X$.
  If $X$ is diagonal with entries $lambda_1, ..., lambda_n$, then
  $
    (op("ad")_X (Y))_(i j) = (lambda_i - lambda_j) Y_(i j).
  $
  Thus the matrix units $E_(i j)$ are eigenvectors of $op("ad")_X$ with eigenvalues
  $lambda_i - lambda_j$, and the kernel of $op("ad")_X$ is the set of matrices commuting with $X$. In particular, if the diagonal entries are distinct, the
  centralizer consists of diagonal matrices, and the exponential formula yields
  $
    (op("Ad")_(exp(t X)) Y)_(i j) = exp(t(lambda_i - lambda_j)) Y_(i j).
  $
] <co4-u6-ex-adjoint-matrices>

== The Lie functor and what it forgets <co4-u6-sec-lie-functor>

Every Lie-group homomorphism differentiates at $e$ to a map between Lie algebras. Because left-invariant vector fields push forward nicely under homomorphisms, this differential automatically preserves brackets.

#theorem("The Lie algebra is a functor")[
  Let $G$ and $H$ be Lie groups. For a Lie-group homomorphism
  $phi : G -> H$, its derivative at the identity is
  $
    op("Lie")(phi) = d phi_e : op("Lie")(G) -> op("Lie")(H).
  $
  This is a Lie-algebra homomorphism. The assignment $G |-> op("Lie")(G)$, $phi |-> d phi_e$ is a functor
  from Lie groups to finite-dimensional real Lie algebras.
] <co4-u6-thm-lie-functor>

#proof[
  $d phi_e$ is linear by definition of the differential. For any $X in op("Lie")(G)$ and $g in G$, differentiating $phi compose L_g = L_(phi(g)) compose phi$ at $e$ gives
  $dif phi_g (X^L_g) = dif L_(phi(g), e) (dif phi_e (X)) = (dif phi_e (X))^L_(phi(g))$, so $X^L$ is $phi$-related to $(dif phi_e (X))^L$. By naturality of the Lie bracket (@dg-prop-lie-bracket), $[X^L, Y^L]$ is $phi$-related to $[(dif phi_e X)^L, (dif phi_e Y)^L]$; evaluating at $e$ yields $d phi_e [X, Y] = [d phi_e X, d phi_e Y]$. Functoriality is the chain rule: $d (psi compose phi)_e = d psi_e compose d phi_e$, and $d ("id"_G)_e = "id"$.
]

The Lie functor is faithful on *connected* Lie groups: by @co4-u6-thm-exp-core, $phi(exp(X)) = exp(d phi_e (X))$, so any two homomorphisms with the same derivative at $e$ agree on the open neighborhood $exp(U)$ of $e$, hence on the open subgroup generated by $exp(U)$, which equals $G$ when $G$ is connected. When $G$ is disconnected, faithfulness fails: on $op("O")(n)$, the determinant map $det : op("O")(n) -> {plus.minus 1}$ and the trivial map $A |-> 1$ both have zero differential at $I$, even though they disagree on reflections.

Between connected *simply connected* groups, the Lie functor becomes full as well as faithful.

#theorem("Integration of Lie-algebra homomorphisms")[
  Let $G$ and $H$ be Lie groups with $G$ connected and simply connected. Then
  every Lie-algebra homomorphism $op(frak(g)) -> op(frak(h))$ is $d phi_e$ for a unique
  Lie-group homomorphism $phi : G -> H$. In particular, for connected simply
  connected $G, H$, the Lie functor induces a bijection
  $
    op("Hom")_(op("LieGrp")) (G, H) tilde.equiv op("Hom")_(op("LieAlg")) (op(frak(g)), op(frak(h))).
  $
] <co4-u6-thm-integration>

*Proof strategy.* Interpret the Lie-algebra homomorphism $psi : op(frak(g)) -> op(frak(h))$ as a left-invariant integrable subbundle of $T(G times H)$ whose local ODE integral graphs yield a smooth local homomorphism near $e_G$, then propagate along paths using simple connectedness of $G$ for path independence.

#proof-sketch[
  A Lie-algebra homomorphism $psi : op(frak(g)) -> op(frak(h))$ defines an integrable distribution (the graph of $psi$ inside $op(frak(g)) plus.o op(frak(h))$) whose left-invariant local ODE solutions---guaranteed by Part VIII's #part-ref(<de-ode-picard-lindelof>, [Picard--Lindel#("\u{00F6}")f]) and #part-ref(<de-ode-thm-smooth-dependence>, [smooth-dependence]) theorems---produce a smooth local homomorphism on a neighborhood of $e_G$. One propagates this local map along paths from $e_G$ to $g in G$: connectedness gives existence, and simple connectedness ensures path-independence via homotopy invariance (monodromy along closed loops). Uniqueness follows because $G$ is connected. The global path-lifting and monodromy step is cited from Etingof, *18.745: Lie Groups and Lie Algebras, I* (LNLG), #("\u{00A7}")8.1 and Lee, *Introduction to Smooth Manifolds*, Ch. 20; no later chapter in Core depends on this global integration theorem.
]

Both topological hypotheses on the source $G$ are sharp. Connectedness is needed for uniqueness: for $G = H = ZZ slash 2 ZZ$ with the discrete topology, the trivial and identity homomorphisms share the zero differential. Simple connectedness is needed for existence: a nonzero homomorphism $op("Lie")(S^1) -> op("Lie")(RR)$ cannot integrate to a homomorphism $S^1 -> RR$, since the continuous image of compact $S^1$ in $RR$ must be a compact subgroup, hence ${0}$. The target $H$, however, need not be simply connected, because path lifting uses simple connectedness only on the domain.

#example("Local agreement, global disagreement")[
  Identify $op("Lie")(S^1)$ with $RR$ by sending $1$ to the tangent vector $2 pi i$ at $1 in S^1$.
  Under this identification, the identity map of Lie algebras $RR -> RR$ integrates to the exponential
  $t |-> e^(2 pi i t)$, a Lie-group homomorphism $RR -> S^1$ which is a covering
  map, not an isomorphism. Here $RR$ is the simply connected universal cover of $S^1$; the two groups share the same
  one-dimensional abelian Lie algebra yet differ globally because the kernel (fiber) of the covering is $ZZ tilde.equiv pi_1 (S^1)$.
] <co4-u6-ex-exp-cover>

#remark("Two different isomorphisms")[
  The Lie functor takes Lie-group isomorphisms to Lie-algebra isomorphisms, but it neither determines the group up to isomorphism nor reflects isomorphisms of morphisms. The covering homomorphism $RR -> S^1$ just exhibited has invertible differential but is not a group isomorphism; this is a witness that $op("Lie")$ is not conservative. Chapter 9 distinguishes these two properties systematically.
] <co4-u6-rem-two-iso>

== $op("SU")(2)$, $op("SO")(3)$ and their representations <co4-u6-sec-su2>

Unlike $RR -> S^1$, where one group is noncompact, the double cover
$op("SU")(2) -> op("SO")(3)$ exhibits two *compact*, connected, non-isomorphic
Lie groups with isomorphic Lie algebras and distinct finite-dimensional
representation theories.

#definition("The special unitary and rotation groups")[
  The *special unitary group* of degree $2$ is
  $
    op("SU")(2) = {A in op("GL")_2 (CC) : A^* A = I, op("det") A = 1}.
  $
  Writing its first column as $(alpha, beta)^T in CC^2$, the unitary and determinant conditions force the matrix to have the form $mat(alpha, -overline(beta); beta, overline(alpha))$ with $|alpha|^2 + |beta|^2 = 1$, identifying $op("SU")(2)$ diffeomorphically with the $3$-sphere $S^3 subset.eq CC^2 tilde.equiv RR^4$. The *special orthogonal group* $op("SO")(3)$ is the group of real orthogonal $3 times 3$ matrices of determinant $1$, a compact connected three-dimensional Lie group.
] <co4-u6-def-su2-so3>

#theorem("The double cover")[
  The map $pi : op("SU")(2) -> op("SO")(3)$ sending a unit quaternion $q$ (corresponding to $A in op("SU")(2)$) to the
  rotation $x |-> q x q^(-1)$ of the purely imaginary quaternions $RR^3$ is a surjective
  Lie-group homomorphism with kernel ${plus.minus I}$, and it is a two-sheeted
  covering map. Consequently $pi_1 (op("SO")(3)) tilde.equiv ZZ slash 2 ZZ$ and
  $op("SU")(2)$ is simply connected.
] <co4-u6-thm-double-cover>

*Proof strategy.* Identify $op("SU")(2)$ multiplicatively with the unit quaternions $HH_1 tilde.equiv S^3$ via $mat(alpha, -overline(beta); beta, overline(alpha)) |-> alpha + j beta$, verify multiplication directly on the generators and general entries, deduce from quaternion conjugation that $x |-> q x q^(-1)$ defines a group homomorphism into $op("SO")(3)$, check surjectivity via axis-angle rotations, and apply the covering-space classification of Part V to $S^3 -> op("SO")(3)$.

#proof-sketch[
  Identify $A(alpha, beta) = mat(alpha, -overline(beta); beta, overline(alpha)) in op("SU")(2)$ ($|alpha|^2 + |beta|^2 = 1$) with the unit quaternion $q = alpha + j beta in HH_1$ (where $alpha, beta in CC = RR plus.o RR i subset.eq HH$). Using $z j = j overline(z)$ for $z in CC$ and $j^2 = -1$, this correspondence preserves multiplication: on generators, $A(i, 0) = op("diag")(i, -i) |-> i$ and $A(0, 1) = mat(0, -1; 1, 0) |-> j$, while their product $A(0, -i) = mat(0, -i; -i, 0)$ maps to $j(-i) = i j = k$; in general, $(alpha_1 + j beta_1)(alpha_2 + j beta_2) = (alpha_1 alpha_2 - overline(beta)_1 beta_2) + j(beta_1 alpha_2 + overline(alpha)_1 beta_2)$ matches $A(alpha_1, beta_1) A(alpha_2, beta_2)$ identically. Since $x |-> q x q^(-1)$ preserves the real span $RR dot 1$, its orthogonal complement ${x_1 i + x_2 j + x_3 k} tilde.equiv RR^3$, and the Euclidean norm $|x|^2$, it defines a continuous (indeed smooth) map into $op("O")(3)$, and the quaternion identity $(q_1 q_2) x (q_1 q_2)^(-1) = q_1 (q_2 x q_2^(-1)) q_1^(-1)$ makes $pi$ a Lie-group homomorphism. It lands in $op("SO")(3)$ because $op("SU")(2) tilde.equiv S^3$ is connected and $det$ is continuous with value $1$ at $I$. Only real unit quaternions commute with $i, j, k$, so $ker pi = {plus.minus 1} = {plus.minus I}$. Surjectivity follows by observing that $q = cos(theta / 2) + sin(theta / 2) u$ (for a unit imaginary quaternion $u$) rotates the plane $u^perp$ by angle $theta$ about axis $u$, and every element of $op("SO")(3)$ is an axis-angle rotation. Since $S^3$ is simply connected (#part-ref(<co4-unit-topology>, [Part V, Chapter 3])) and each fiber has two elements ${plus.minus q}$, the classification of covering spaces identifies $pi_1 (op("SO")(3)) tilde.equiv ZZ slash 2 ZZ$. The full quaternion-matrix and covering-neighborhood verification is given in Etingof (LNLG), #("\u{00A7}")#("\u{00A7}")2.5--2.6 and Hall, Ch. 1.
]

Because the covering map $pi$ is a local diffeomorphism, $d pi_e$ is a
Lie-algebra isomorphism; infinitesimal data at the identity therefore cannot
distinguish $op("SU")(2)$ from $op("SO")(3)$.

#example("A 2 pi rotation in SO(3) versus SU(2)")[
  Consider the curve $q(t) = cos(t / 2) + sin(t / 2) k$ in $op("SU")(2)$ for $0 <= t <= 2 pi$. Under the double cover $pi : op("SU")(2) -> op("SO")(3)$, $pi(q(t))$ is rotation by angle $t$ about the $z$-axis: at $t = 2 pi$ it completes a full turn and returns to $I in op("SO")(3)$, forming a non-contractible loop representing the generator of $pi_1 (op("SO")(3)) tilde.equiv ZZ slash 2 ZZ$. Its unique lift to $op("SU")(2)$ starting at $q(0) = I$, however, ends at $q(2 pi) = -I != I$ and only closes at $t = 4 pi$.
] <co4-u6-ex-belt-trick>

#proposition("The Lie algebras of the two groups agree")[
  As real Lie algebras, $op(frak(s) frak(u))(2)$ and $op(frak(s) frak(o))(3)$ are isomorphic; both are
  three-dimensional with a basis $J_1, J_2, J_3$ satisfying
  $
    [J_i, J_j] = epsilon_(i j k) J_k.
  $
] <co4-u6-prop-su2-so3>

*Proof strategy.* Exhibit the explicit Pauli-matrix basis $J_i = -i sigma_i / 2$ of $op(frak(s) frak(u))(2)$ and skew-symmetric rotation generators $L_i$ of $op(frak(s) frak(o))(3)$, then compare their structure constants directly.

#proof[
  $op(frak(s) frak(u))(2)$ consists of the traceless skew-Hermitian $2 times 2$ matrices, with basis
  $J_i = -i sigma_i / 2$ for the Pauli matrices
  $ sigma_1 = mat(0, 1; 1, 0), quad sigma_2 = mat(0, -i; i, 0), quad sigma_3 = mat(1, 0; 0, -1); $
  a direct matrix computation gives $[J_1, J_2] = J_3$ and cyclic permutations. $op(frak(s) frak(o))(3)$ consists of the real
  skew-symmetric $3 times 3$ matrices, with basis $(L_i)_(a b) = -epsilon_(i a b)$ generating infinitesimal rotations in the
  coordinate planes; direct multiplication gives $[L_i, L_j] = epsilon_(i j k) L_k$.
  Sending $J_i |-> L_i$ is therefore a Lie-algebra isomorphism.
]

#recall("Complete reducibility and irreducibles of SU(2)")[
  Following #part-ref(<co4-unit-representation>, [Part IV, Chapter 6]), a finite-dimensional representation $rho : G -> op("GL")(V)$ is *irreducible* if $V != 0$ has no proper nonzero $G$-invariant subspaces. For Lie groups in this section we require representations to be smooth. Over $CC$, the compact group $op("SU")(2)$ has---up to isomorphism---a unique smooth irreducible complex representation $V_n$ of complex dimension $n + 1$ (hence real dimension $2(n + 1)$) for every integer $n >= 0$, realized on homogeneous polynomials of degree $n$ in two complex variables $z_1, z_2$ via $(rho_n (A) P)(z) = P(A^(-1) z)$.
]

Pulling back along $pi : op("SU")(2) -> op("SO")(3)$ identifies representations of $op("SO")(3)$ with precisely those representations of $op("SU")(2)$ that act trivially on $ker pi = {plus.minus I}$.

#theorem("Descent to the rotation group")[
  A smooth finite-dimensional representation $rho : op("SU")(2) -> op("GL")(V)$ factors
  through $pi$ as $rho = tilde(rho) compose pi$ for a smooth representation
  $tilde(rho)$ of $op("SO")(3)$ if and only if $rho(-I) = "id"_V$:
  $
    (exists tilde(rho) : op("SO")(3) -> op("GL")(V) "smooth representation", \
      rho = tilde(rho) compose pi) quad <=> quad rho(-I) = "id"_V.
  $
  On the irreducible $V_n$ of dimension $n + 1$, $-I$ acts as $(-1)^n$. Hence exactly the
  odd-dimensional irreducibles $V_0, V_2, V_4, dots$ descend to
  $op("SO")(3)$.
] <co4-u6-thm-descend>

#proof[
  If $rho = tilde(rho) compose pi$ then $rho(-I) = tilde(rho)(pi(-I)) = tilde(rho)(I) = "id"_V$, since $-I in ker pi$. Conversely, if
  $rho(-I) = "id"_V$, then $rho$ is constant on the fibers ${g, -g}$ of $pi$, so $tilde(rho)(pi(g)) := rho(g)$ is a well-defined group homomorphism. Because $pi$ is a local diffeomorphism, every point in $op("SO")(3)$ has an open neighborhood $U$ admitting a smooth local section $s : U -> op("SU")(2)$, and $tilde(rho)|_U = rho compose s$ is smooth. On $V_n$ (homogeneous degree-$n$ polynomials in $z_1, z_2$), $-I$ maps $z |-> -z$, so $(rho_n (-I) P)(z) = P(-z) = (-1)^n P(z)$. Thus $rho_n (-I) = "id"$ iff $n$ is even (dimension $n + 1$ is odd).
]

#example("Spin one half does not descend")[
  Take $n = 1$: $V_1 = CC^2$ is the standard defining representation of $op("SU")(2)$,
  and $-I$ acts as $-"id"_(CC^2)$. By @co4-u6-thm-descend, $V_1$ is not the pullback of any
  representation of $op("SO")(3)$: rotating by angle $2 pi$ is the identity in $op("SO")(3)$, whereas its lifted path in $op("SU")(2)$ goes from $I$ to $-I$ and flips the sign of vectors in $CC^2$. This is the mathematical content of the statement that spin one half is a representation of the double cover and not of the rotation group. By contrast, $V_2$ ($n = 2$, complex dimension $3$, real dimension $6$) satisfies $(-1)^2 = +1$ and descends: under $V_2 tilde.equiv op(frak(s) frak(u))(2) times.o_RR CC$, it descends to the complexification $RR^3 times.o_RR CC tilde.equiv CC^3$ of the defining real three-dimensional representation of $op("SO")(3)$ on $op(frak(s) frak(u))(2) tilde.equiv RR^3$ (where $-I$ likewise acts as the identity).
] <co4-u6-ex-spin-half>

#remark("What the example separates")[
  This example separates four layers that are often conflated. The Lie algebras
  $op(frak(s) frak(u))(2)$ and $op(frak(s) frak(o))(3)$ are isomorphic, so the *infinitesimal*
  representation theory is identical; the groups are not isomorphic, so the *global*
  representation theory differs; the difference is detected by the fundamental
  group, which is $1$ for $op("SU")(2)$ and $ZZ slash 2 ZZ$ for $op("SO")(3)$;
  and the difference is *not* detected by homology with real coefficients, since
  both groups are compact connected orientable three-manifolds with the same real
  homology.
] <co4-u6-rem-separates>

Differentiating at the identity maps every Lie group into the linear world of Lie algebras, and the exponential map reconstructs multiplication locally via one-parameter subgroups. Whenever global topology is trivialized---namely on connected, simply connected groups---infinitesimal data captures all homomorphisms; otherwise, discrete kernels such as $ZZ$ in $RR -> S^1$ or ${plus.minus I}$ in $op("SU")(2) -> op("SO")(3)$ remain invisible to the Lie algebra.

#key-idea[
  The *Lie algebra* $op("Lie")(G) = T_e G$ equipped with the commutator of left-invariant vector fields gives a functor $G |-> op("Lie")(G)$ linked back to $G$ by the *exponential map* $exp : op("Lie")(G) -> G$ and the identity $op("ad")_X Y = [X, Y]$. Between connected simply connected Lie groups, $op("Lie")$ is full and faithful; on non-simply-connected groups, global covering topology ($pi_1$) governs which Lie-algebra homomorphisms and representations descend. With Lie groups in place, Chapter 3 turns from vector fields to alternating differential forms and integration.
]

== Exercises <co4-u6-sec-lie-exercises>

#exercise("Connectedness and the Lie functor")[
  Verify that $op("O")(n)$ and $op("SO")(n)$ have the same Lie algebra $op(frak(s) frak(o))(n) = {A in M_n (RR) : A^T + A = 0}$. Exhibit two distinct Lie-group homomorphisms $op("O")(n) -> {plus.minus 1}$ with the same differential at $I$, and explain why this does not contradict faithfulness of $op("Lie")$ on connected groups.
] <co4-u6-exer-on-vs-son>

#exercise("Adjoint action in su(2)")[
  Using the basis $J_i = -i sigma_i / 2$ of $op(frak(s) frak(u))(2)$, compute $exp(t J_3)$ explicitly as a $2 times 2$ unitary matrix and verify directly that $op("Ad")_(exp(t J_3))(J_1) = (cos t) J_1 + (sin t) J_2$, matching $exp(t op("ad")_(J_3))(J_1)$.
] <co4-u6-exer-su2-so3-brackets>

#exercise("Failure of surjectivity of exp on SL(2, R)")[
  Verify directly that if $B in op(frak(s) frak(l))_2 (RR)$ has $op("tr")(B) = 0$, its eigenvalues are either real opposite pairs $plus.minus lambda$ or pure imaginary pairs $plus.minus i mu$. Deduce that $exp(B)$ always satisfies $op("tr")(exp(B)) >= -2$, and explain why $mat(-2, 0; 0, -1/2) in op("SL")_2 (RR)$ does not lie in the image of $exp$.
] <co4-u6-exer-sl2-exp>

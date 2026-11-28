#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note, solution, lean-source
#import "/notes/parts/04-algebra-representation/lib.typ": reading-guide
#import "/notes/common/lean.typ": lean-snippet

= Linear Operators and Structure <co3-unit-operators>

In Chapter 3 we turned a linear map $T : V -> V$ on a finite-dimensional space into an $n times n$ grid of numbers by choosing an ordered basis, yet changing the basis produces an entirely different matrix for the very same map. In the standard basis of $RR^2$, reflection across the line $y = x$ has matrix $mat(0, 1; 1, 0)$, whereas aligning the basis with the mirror line $(1, 1)$ and its perpendicular $(1, -1)$ simplifies the matrix to $mat(1, 0; 0, -1)$---two pure axis scalings. When can an arbitrary operator be simplified to a diagonal or upper-triangular matrix by changing basis, and why does a $90 degree$ plane rotation $mat(0, -1; 1, 0)$ resist every such simplification over $RR$ while splitting cleanly over $CC$?

Even when scaling directions span the whole space, they need not be perpendicular: $mat(1, 1; 0, 2)$ stretches along $(1, 0)$ and $(1, 1)$ at a $45 degree$ angle, skewing lengths and angles. Pinning down separately what depends only on finite dimension, what requires polynomial factorization in the scalar field $K$, and what requires a geometric notion of length and angle on $RR$ or $CC$ produces a complete hierarchy of structure theorems---leading to orthonormal bases of eigenvectors without ever introducing determinants.

#prerequisites[
  - *Formal Part IV Core:* Polynomial rings $K[x]$, greatest common divisors, B#("\u{00E9}")zout's identity, and the PID property from Chapter 2 (@co3-unit-rings, @co3-lem-kx-pid); finite-dimensional vector spaces, bases, dimension, linear maps, kernels, images, rank--nullity, quotients, dual spaces $V^*$, dual bases, and $K[x]$-modules from Chapter 3 (@co3-unit-modules, @co3-def-dimension, @co3-thm-rank-nullity, @co3-thm-dual-basis, @co3-prop-polynomial-modules); field extensions, splitting of polynomials, and algebraically closed fields from @ext3B (@co3-def-extension, @ext3B-thm-splitting-exists).
  - *Informal intuition (for motivation only):* $2 times 2$ and $3 times 3$ real matrix computations, planar rotations and reflections, and Euclidean dot products motivate concrete examples without entering Core proofs.
]

#reading-guide((
  ([Matrix representations], [---], [3C], [---]),
  ([Eigenvalues, invariant subspaces, minimal polynomial], [---], [5A--5B], [---]),
  ([Upper-triangular form and diagonalization], [---], [5C--5D], [---]),
  ([Inner products, norms, orthonormal bases], [---], [6A--6B], [---]),
  ([Orthogonal complements], [---], [6C], [---]),
  ([Adjoints, self-adjoint and normal operators], [---], [7A], [---]),
  ([The spectral theorem], [---], [7B--7C], [---]),
))

Among the three reference texts, only Axler treats linear operators (Judson stops at vector-space definitions, and 18.901 omits operators). Every proof below avoids determinants: eigenvalues come from the minimal polynomial, and the characteristic polynomial appears only in the worked solution of @co3-exer-op-spectral-two as a two-dimensional check.

== Matrices and Coordinate Representations <co3-sec-matrices>

#recall("Bases, linear maps, and dual bases (Chapter 3)")[
  By @co3-def-basis, an ordered basis $B = (v_1, dots, v_n)$ of $V$ expresses every $v in V$ uniquely as a linear combination of $v_1, dots, v_n$, and a linear map $T : V -> W$ is uniquely fixed by the values $T(v_1), dots, T(v_n)$. By @co3-thm-dual-basis, the dual space $V^* = "Hom"_K (V, K)$ carries the dual basis $(f_1, dots, f_n)$ defined by $f_i (v_j) = delta_(i j)$.
]

Fixing ordered bases turns vectors into coordinate tuples and linear maps into rectangular arrays whose columns record the images of basis vectors.

#definition("Coordinate vector and matrix of a linear map")[
  Let $V$ be a finite-dimensional $K$-vector space with ordered basis $B = (v_1, dots, v_n)$. Every $v in V$ has a unique expression

  $
    v = sum_i lambda_i v_i.
  $

  Its *coordinate vector* is

  $
    [v]_B = (lambda_1, dots, lambda_n) in K^n.
  $

  Let $W$ have ordered basis $C = (w_1, dots, w_m)$. The *matrix of $T : V -> W$ with respect to $B$ and $C$* is the $m times n$ matrix $[T]_C^B$ whose $j$-th column is $[T (v_j)]_C$; equivalently,

  $
    T (v_j) = sum_i a_(i j) w_i.
  $
] <co3-def-matrix>

When $V = W$ and $B = C$ we write $[T]_B$ for $[T]_B^B$. The next example checks directly how changing the ordered basis changes the coordinate array of the same operator.

#example([Coordinate matrices of an operator in two bases])[
  Let $T : RR^2 -> RR^2$ be given by $T(x, y) = (2 x + y, 3 y)$. In the standard basis $B = (e_1, e_2)$, we have $T(e_1) = (2, 0)$ and $T(e_2) = (1, 3)$, so $[T]_B = mat(2, 1; 0, 3)$. Now take $B' = (v_1, v_2)$ with $v_1 = (1, 0)$ and $v_2 = (1, 1)$. Then $T(v_1) = 2 v_1$ and $T(v_2) = (3, 3) = 3 v_2$, so $[T]_(B') = mat(2, 0; 0, 3)$. Both matrices describe the same operator $T$, yet the off-diagonal entry $1$ disappears in $B'$.
] <co3-ex-matrix-bases>

Matrix multiplication is defined so that passing to coordinates turns composition of linear maps into multiplication of matrices.

#proposition("Composition is matrix multiplication")[
  Let $U, V, W$ have ordered bases $B, C, D$ and let $T : U -> V$, $S : V -> W$ be linear. Then $[S compose T]_D^B = [S]_D^C [T]_C^B$.
] <co3-prop-matrix-composite>

#proof[
  *Proof strategy.* Expand $(S compose T)(u_j)$ in the basis $D$ by inserting the coordinate expansion of $T(u_j)$ in $C$ and applying linearity of $S$; matching coefficients reads off the $(k, j)$ entry of the matrix product.

  Write $[T]_C^B = (a_(i j))$ and $[S]_D^C = (b_(k i))$. Then

  $
    T (u_j) &= sum_i a_(i j) v_i, \
    S (v_i) &= sum_k b_(k i) w_k.
  $

  The composition calculation is

  $
    (S compose T)(u_j) &= S (sum_i a_(i j) v_i) \
      &= sum_i a_(i j) sum_k b_(k i) w_k \
      &= sum_k (sum_i b_(k i) a_(i j)) w_k,
  $
  so the $(k, j)$ entry of $[S compose T]_D^B$ is $sum_i b_(k i) a_(i j)$, which is the $(k,j)$ entry of the product. The whole computation is the associativity and distributivity of finite sums: the same proof works for finite free modules over any commutative ring.
]

Applying @co3-prop-matrix-composite to $T = id_V compose T compose id_V$ translates a change of ordered basis into conjugation by an invertible matrix.

#theorem("Change of basis")[
  Let $B, B'$ be ordered bases of $V$ and let $P = [id_V]_B^(B')$, the matrix whose columns are the $B'$ vectors in $B$-coordinates. Then $P$ is invertible and, for every $T : V -> V$, $[T]_(B') = P^(-1) [T]_B P$.
] <co3-thm-change-of-basis>

#proof[
  $P$ is invertible because $id_V$ is, with inverse $[id_V]_(B')^B$ by @co3-prop-matrix-composite. Applying that proposition to $id_V compose T compose id_V = T$, with the identity read in the bases indicated, gives

  $
    [T]_(B') &= [id_V]_(B')^B [T]_B [id_V]_B^(B') \
      &= P^(-1) [T]_B P.
  $
]

Because changing basis conjugates the matrix of an operator, two matrices represent the same linear operator up to choice of basis precisely when they are conjugate.

#definition("Similar matrices")[
  Square matrices $A, A' in M_n (K)$ are *similar* if one is obtained from the other by conjugation by an invertible matrix:
  $
    A "and" A' "are similar" quad <=> quad exists P in op("GL")_n (K), quad A' = P^(-1) A P.
  $
] <co3-def-similar>

#example([Checking similarity and non-similarity])[
  In @co3-ex-matrix-bases, the transition matrix from $B' = ((1, 0), (1, 1))$ to $B = (e_1, e_2)$ is $P = [id]_(B)^(B') = mat(1, 1; 0, 1)$, with $P^(-1) = mat(1, -1; 0, 1)$. Direct multiplication confirms
  $
    P^(-1) mat(2, 1; 0, 3) P = mat(1, -1; 0, 1) mat(2, 1; 0, 3) mat(1, 1; 0, 1) = mat(2, 0; 0, 3).
  $
  By contrast, the identity matrix $I_2$ is similar only to itself, since $P^(-1) I_2 P = I_2$ for every invertible $P$: no basis change can turn a nonzero non-scalar operator into $I_2$.
] <co3-ex-similarity-check>

Similarity is an equivalence relation, and by @co3-thm-change-of-basis the matrices of a fixed operator across all ordered bases form one similarity class. For the dual map (@co3-def-dual), passing to dual bases transposes the matrix.

#proposition("The matrix of the dual is the transpose")[
  Let $V, W$ be finite-dimensional, let $B, C$ be bases and $T : V -> W$ linear with $A = [T]_C^B$. Let $C^*$, $B^*$ be the dual bases. Then $[T^*]_(B^*)^(C^*) = A^T$.
] <co3-proposition-dual-transpose>

#proof[
  Write $B = (v_1, dots, v_n)$, $C = (w_1, dots, w_m)$, with dual bases $f_i$ and $g_j$. Then

  $
    T (v_k) = sum_i a_(i k) w_i.
  $

  The $(i,k)$ entry of $[T^*]_(B^*)^(C^*)$ is determined by

  $
    T^*(g_k) = sum_i b_(i k) f_i.
  $

  Evaluating both sides at $v_j$ gives $b_(j k) = (T^* g_k)(v_j) = g_k (T v_j) = a_(k j)$. Hence $b_(i k) = a_(k i)$, which is the transpose.
]

The last result depends on both dual bases being bases, which requires finite dimension by @co3-thm-dual-basis. Without it the statement has no finite matrix to be about.

#remark("Operators are not matrices")[
  A matrix is not an operator: it is the description of an operator relative to two ordered bases. Every statement in this chapter that is about operators---having an eigenvalue, being diagonalizable, being self-adjoint once an inner product is fixed---is invariant under change of basis, which by @co3-thm-change-of-basis is conjugation. A statement about individual entries of a matrix is not invariant, and the two kinds of statement must not be confused. For instance, $A v = lambda v$ holds if and only if $(P^(-1) A P)(P^(-1) v) = lambda (P^(-1) v)$, so the set of eigenvalues is intrinsic to $T$.
]

== Eigenvalues, Invariant Subspaces and Diagonalization <co3-sec-eigen>

#recall("Rank--nullity and polynomial ideals (Chapters 2\u{2013}3)")[
  By @co3-thm-rank-nullity, a linear endomorphism $S : V -> V$ of a finite-dimensional vector space is injective if and only if it is surjective, if and only if it is invertible. By @co3-lem-kx-pid, $K[x]$ is a principal ideal domain, so coprime polynomials $q_1, dots, q_r in K[x]$ satisfy a B#("\u{00E9}")zout identity $sum_i a_i q_i = 1$.
]

The simplest basis in which to view $T : V -> V$ is one consisting of directions that $T$ merely scales rather than mixing.

#definition("Eigenvalue, eigenvector, eigenspace")[
  Let $V$ be a $K$-vector space and $T : V -> V$ linear. A scalar $lambda in K$ is an *eigenvalue* of $T$ if $T (v) = lambda v$ for some nonzero vector $v in V$ (an *eigenvector* for $lambda$), and the *eigenspace* $E_lambda = "ker"(T - lambda id_V)$ is the set of eigenvectors for $lambda$ together with $0$:
  $
    lambda "is an eigenvalue of" T &<=> exists v in V, thin (v != 0 and T (v) = lambda v), \
    E_lambda &= {v in V : T (v) = lambda v}.
  $
] <co3-def-eigenvalue>

Notice the asymmetry between $0$ as a scalar and $0$ as a vector: $lambda = 0$ is a valid eigenvalue whenever $"ker" T != 0$, whereas $v = 0$ is never an eigenvector (otherwise every scalar would satisfy $T(0) = lambda dot 0$).

#example([Eigenvalues and eigenspaces over $RR$ versus $CC$])[
  (a) Let $S : RR^2 -> RR^2$ be reflection across $y = x$, so $S(x, y) = (y, x)$. Solving $S(x, y) = lambda (x, y)$ gives $y = lambda x$ and $x = lambda y$, so $(1 - lambda^2) x = 0$. The eigenvalues are $lambda = 1$ with eigenspace $E_1 = RR(1, 1)$ and $lambda = -1$ with eigenspace $E_(-1) = RR(1, -1)$.

  (b) By contrast, let $R : RR^2 -> RR^2$ be $90 degree$ counterclockwise rotation, $R(x, y) = (-y, x)$. Then $R(x, y) = lambda (x, y)$ forces $-y = lambda x$ and $x = lambda y$, hence $(lambda^2 + 1) x = 0$. Since $lambda^2 + 1 = 0$ has no solution in $RR$, $R$ has no real eigenvalues at all. Viewing the same matrix over $CC$, the solutions $lambda = plus.minus i$ yield eigenspaces $E_i = CC(1, -i)$ and $E_(-i) = CC(1, i)$.
] <co3-ex-eigen-reflection-rotation>

In finite dimension, detecting eigenvalues reduces to testing whether $T - lambda id_V$ fails to be invertible.

#proposition("Eigenvalues as non-invertibility")[
  Let $V$ be finite-dimensional and $T : V -> V$ linear. Then $lambda$ is an eigenvalue of $T$ if and only if $T - lambda id_V$ is not invertible, if and only if $dim "ker"(T - lambda id_V) > 0$.
] <co3-prop-eigenvalue-noninvertible>

#proof[
  The three statements are equivalent by definition and by @co3-thm-rank-nullity applied to $T - lambda id_V$: a linear endomorphism of a finite-dimensional space is injective exactly when it is surjective, and hence invertible. Finite dimension is used here and nowhere else in the proof; over an infinite-dimensional space an injective operator with no eigenvalue exists, as the shift operator in Part IV's Extended Note 4 (@ext3D) illustrates.
]

Over an algebraically closed field, finite dimension bounds $dim L (V) = (dim V)^2$ and produces an annihilating polynomial of $T$, yielding an eigenvalue without determinants.

#theorem("Existence of eigenvalues over an algebraically closed field")[
  Let $K$ be algebraically closed, let $V$ be a finite-dimensional $K$-vector space with $dim V >= 1$, and let $T : V -> V$ be linear. Then $T$ has an eigenvalue.
] <co3-thm-eigenvalue-exists>

#proof[
  *Proof strategy.* Because the space of endomorphisms $L(V)$ has finite dimension $n^2$, the powers $id, T, dots, T^(n^2)$ are linearly dependent, yielding a nonzero polynomial $p$ with $p(T) = 0$. Picking $p$ of least degree and factoring out a root $lambda$ over the algebraically closed field $K$ writes $p = (x - lambda) q$ with $q(T) != 0$, so any nonzero vector in the image of $q(T)$ is annihilated by $T - lambda id$.

  The space $L (V)$ of linear endomorphisms of $V$ has dimension $n^2$ when $n = dim V$ (identifying operators with $n times n$ matrices via any fixed basis), so the $n^2 + 1$ operators $id, T, T^2, dots, T^(n^2)$ are linearly dependent. Hence there is a nonzero polynomial $p in K [x]$ with $p (T) = 0$: choose $p$ of least degree among the nonzero annihilating polynomials and make it monic (note $deg p >= 1$ because $id != 0$ for $dim V >= 1$).

  Because $K$ is algebraically closed, $p$ has a root $lambda in K$, so $p = (x - lambda) q$ with $deg q = deg p - 1$. By minimality of $p$, $q (T) != 0$, so there is $v in V$ with $q (T) v != 0$. Then $(T - lambda id)(q (T) v) = p (T) v = 0$, so $q (T) v$ is an eigenvector with eigenvalue $lambda$.

  The argument uses finite dimension to produce $p$, and the hypothesis on $K$ to produce $lambda$. Over $RR$ the polynomial $x^2 + 1$ has no root, and the rotation of @co3-ex-eigen-reflection-rotation and @co3-ex-rotation has no real eigenvalue.
]

Eigenvectors span one-dimensional subspaces sent into themselves by $T$. Relaxing one-dimensionality to arbitrary subspaces isolates the basic decomposition blocks of a linear operator.

#definition("Invariant subspace")[
  A subspace $U subset.eq V$ is *$T$-invariant* if $T$ maps $U$ into itself:
  $
    T (U) subset.eq U quad <=> quad forall u in U, thin T (u) in U.
  $
  Then $T$ restricts to an operator $T|_U$ on $U$, and the one-dimensional $T$-invariant subspaces are precisely the lines spanned by eigenvectors.
] <co3-def-invariant>

#example([Invariant subspaces of a shear versus a rotation])[
  For any operator $T : V -> V$, the trivial subspaces $0$ and $V$, every eigenspace $E_lambda$, $"ker" T$, and $"im" T$ are $T$-invariant. For the shear $T(x, y) = (x + y, y)$ on $K^2$, the $x$-axis $K e_1$ is invariant because $T(x, 0) = (x, 0)$; in fact $K e_1$ is its *only* one-dimensional invariant subspace, since any other line $K(a, 1)$ satisfies $T(a, 1) = (a + 1, 1) in.not K(a, 1)$. By contrast, the rotation $R$ of @co3-ex-eigen-reflection-rotation has *no* one-dimensional invariant subspaces over $RR$ at all, because a one-dimensional invariant subspace would be spanned by an eigenvector.
] <co3-ex-invariant-subspaces>

Before testing when eigenvectors span $V$, we check that eigenvectors attached to distinct eigenvalues can never cancel against one another.

#lemma("Eigenvectors for distinct eigenvalues are independent")[
  Let $T : V -> V$ be linear and let $v_1, dots, v_m$ be eigenvectors with pairwise distinct eigenvalues $lambda_1, dots, lambda_m$. Then $v_1, dots, v_m$ are linearly independent.
] <co3-lem-eigenvectors-independent>

#proof[
  Suppose

  $
    sum_i c_i v_i = 0.
  $

  For each $i$ apply the operator $product_(j != i) (T - lambda_j id)$: every term with $j != i$ is killed because $(T - lambda_j id)(v_j) = 0$ and the factors commute, while the $i$-th term becomes $c_i product_(j != i) (lambda_i - lambda_j) v_i$. The product $product_(j != i) (lambda_i - lambda_j)$ is nonzero because the eigenvalues are distinct. Since $v_i != 0$ as well, $c_i = 0$. This holds for every $i$.
]

Distinctness of the eigenvalues in @co3-lem-eigenvectors-independent is essential: inside a single two-dimensional eigenspace such as $E_1 = K^2$ for $id_(K^2)$, the eigenvectors $(1, 0)$, $(0, 1)$, and $(1, 1)$ all share eigenvalue $1$ and are linearly dependent. Grouping eigenvectors by eigenspace converts independence into a direct-sum test for diagonalizability.

#theorem("The diagonalization criterion")[
  Let $V$ be a finite-dimensional $K$-vector space and $T : V -> V$ linear. Then $T$ is *diagonalizable*---there is a basis of $V$ consisting of eigenvectors of $T$---if and only if

  $
    V = plus.o_lambda E_lambda
  $

  if and only if

  $
    sum_lambda dim E_lambda = dim V.
  $
] <co3-thm-diagonalisable-criterion>

#proof[
  *Proof strategy.* Use @co3-lem-eigenvectors-independent to verify that the sum of distinct eigenspaces is always direct, then match bases of the eigenspaces with eigenbases of $V$ and count dimensions.

  If $V = plus.o_lambda E_lambda$, take a basis of each nonzero eigenspace $E_lambda$; the union spans $V$ by definition of the sum and is linearly independent by @co3-lem-eigenvectors-independent (any linear relation among vectors from different eigenspaces sums vectors from each $E_lambda$ to $0$, forcing each $E_lambda$-component to be $0$, and each basis of $E_lambda$ is independent), so it is a basis of eigenvectors. Conversely, a basis of eigenvectors spans $V$ by eigenvectors, so

  $
    V = sum_lambda E_lambda;
  $

  the sum is direct because a relation $sum_lambda u_lambda = 0$ with $u_lambda in E_lambda$ forces every nonzero $u_lambda$ to violate @co3-lem-eigenvectors-independent, so each $u_lambda = 0$. Finally, for subspaces in direct sum (finite in number because $dim V$ is finite), $dim(plus.o_lambda E_lambda) = sum_lambda dim E_lambda$, so $sum_lambda E_lambda$ equals $V$ if and only if $sum_lambda dim E_lambda = dim V$.
]

#example("A non-diagonalizable operator")[
  Let $T : K^2 -> K^2$ have matrix $mat(0, 1; 0, 0)$. Its only eigenvalue is $0$, since $T - lambda id$ has matrix $mat(-lambda, 1; 0, -lambda)$, which is invertible for $lambda != 0$; and $E_0 = "ker" T$ is one-dimensional, spanned by $e_1$. The sum of the eigenspace dimensions is $1 < 2$, so $T$ is not diagonalizable by @co3-thm-diagonalisable-criterion. This example works over every field: the failure has nothing to do with the field, only with the operator.
] <co3-ex-nondiagonalisable>

For $mat(0, 1; 0, 0)$ the obstruction is the repeated root $0$ of $x^2$; the minimal polynomial isolates this algebraic obstruction for any finite-dimensional operator.

#definition("Minimal polynomial")[
  Let $V$ be a finite-dimensional $K$-vector space and $T : V -> V$ linear. The *minimal polynomial* $m_T in K [x]$ is the monic polynomial of least degree with $m_T (T) = 0$. It exists by the argument of @co3-thm-eigenvalue-exists, and it divides every polynomial $p$ with $p (T) = 0$, because $K [x]$ is a principal ideal domain and the annihilating polynomials form an ideal.
] <co3-def-minimal-polynomial>

More explicitly, if $p(T) = 0$, dividing $p$ by $m_T$ in $K[x]$ (@co3-lem-kx-pid) gives $p = q m_T + r$ with $r = 0$ or $deg r < deg m_T$; evaluating at $T$ gives $r(T) = 0$, so minimality forces $r = 0$. Moreover, a scalar $lambda in K$ is a root of $m_T$ if and only if $lambda$ is an eigenvalue of $T$: if $T v = lambda v$ ($v != 0$) then $0 = m_T (T) v = m_T (lambda) v$ gives $m_T (lambda) = 0$, while conversely writing $m_T = (x - lambda) q$ makes any nonzero vector in $"im" q(T)$ an eigenvector for $lambda$.

#example([Minimal polynomials of a reflection, a nilpotent shift, and a rotation])[
  (a) For the reflection $S(x, y) = (y, x)$ of @co3-ex-eigen-reflection-rotation, $S^2 = id$, so $S$ satisfies $x^2 - 1 = (x - 1)(x + 1)$; since $S$ is not a scalar multiple of $id$, no linear polynomial annihilates $S$, hence $m_S (x) = (x - 1)(x + 1)$, which is split and square-free over every field of characteristic $!= 2$.

  (b) For $T = mat(0, 1; 0, 0)$ of @co3-ex-nondiagonalisable, $T != 0$ while $T^2 = 0$, so $m_T (x) = x^2$ has the repeated root $0$.

  (c) For the $90 degree$ rotation $R = mat(0, -1; 1, 0)$, $R^2 + I = 0$ and $R$ is not scalar, so $m_R (x) = x^2 + 1$. Over $RR$ this polynomial does not factor into linear factors; over $CC$ it splits as $(x - i)(x + i)$, explaining why $R$ is diagonalizable over $CC$ but not over $RR$.
] <co3-ex-minimal-polynomials>

The pattern across all three examples holds in complete generality: diagonalizability is governed entirely by whether $m_T$ splits into *distinct* linear factors in $K[x]$.

#theorem("Diagonalizable if and only if the minimal polynomial is split and square-free")[
  Let $V$ be a finite-dimensional $K$-vector space and $T : V -> V$ linear. Then $T$ is diagonalizable if and only if $m_T$ is a product of distinct linear factors in $K [x]$.
] <co3-thm-minimal-polynomial-criterion>

#proof[
  *Proof strategy.* When $m_T = product_(i=1)^r (x - lambda_i)$ has distinct linear factors, the deleted products $q_i = m_T slash (x - lambda_i)$ have greatest common divisor $1$ in $K[x]$, so B#("\u{00E9}")zout's identity produces projections summing to $id_V$ that land inside the respective eigenspaces. Conversely, on a diagonalizable operator the product of $(T - lambda_i id)$ over the distinct eigenvalues kills every eigenvector in a basis, hence annihilates $T$.

  *(If.)* If $V = 0$, the empty basis is an eigenbasis. Otherwise suppose $m_T = product_(i=1)^r (x - lambda_i)$ with $lambda_1, dots, lambda_r in K$ distinct. Set $q_i = m_T slash (x - lambda_i) = product_(j != i) (x - lambda_j)$. No linear factor $(x - lambda_k)$ divides every $q_i$ (since $x - lambda_k$ does not divide $q_k$ when the $lambda_j$ are distinct), and $K[x]$ is a PID (@co3-lem-kx-pid) in which $m_T$ factors completely, so $gcd(q_1, dots, q_r) = 1$. By B#("\u{00E9}")zout's identity in $K[x]$, there exist polynomials $a_1, dots, a_r in K[x]$ with

  $
    sum_(i=1)^r a_i q_i = 1.
  $

  Substituting $T$ into this polynomial identity (via the evaluation homomorphism $K[x] -> L(V)$ of @co3-prop-polynomial-modules) yields

  $
    sum_(i=1)^r a_i (T) q_i (T) = id_V.
  $

  For every $v in V$, set $w_i = a_i (T) q_i (T) v$, so $v = sum_(i=1)^r w_i$. Since $(x - lambda_i) q_i = m_T$, we have

  $
    (T - lambda_i id_V)(w_i) = a_i (T) m_T (T) v = 0,
  $

  so $w_i in E_(lambda_i)$. Thus $V = sum_(i=1)^r E_(lambda_i)$. By @co3-lem-eigenvectors-independent this sum is direct ($V = plus.o_(i=1)^r E_(lambda_i)$), so $T$ is diagonalizable by @co3-thm-diagonalisable-criterion.

  *(Only if.)* Suppose $T$ is diagonalizable with an eigenbasis $(v_1, dots, v_n)$ and distinct eigenvalues $lambda_1, dots, lambda_r in K$. Put $p(x) = product_(i=1)^r (x - lambda_i)$. Each basis vector $v_k$ satisfies $(T - lambda_j id_V) v_k = 0$ for the eigenvalue $lambda_j$ of $v_k$; since the operators $(T - lambda_i id_V)$ commute, $p(T) v_k = 0$ for every $k = 1, dots, n$. Hence $p(T) = 0$. By @co3-def-minimal-polynomial, $m_T$ divides $p$, and since $p$ is a product of distinct linear factors in $K[x]$ and $m_T$ is monic of degree $>= 1$ (if $dim V >= 1$; for $dim V = 0$, $m_T = 1$ is the empty product), $m_T$ itself is a product of distinct linear factors in $K[x]$.
]

#remark("Link to module primary decomposition")[
  The B#("\u{00E9}")zout splitting in @co3-thm-minimal-polynomial-criterion is the square-free case of primary decomposition for finitely generated torsion $K[x]$-modules, proved in general in #note-ref(<ext3C>, [Part IV's Extended Note on module theory]).
]

== Upper-Triangular Form <co3-sec-triangular>

Dropping the requirement that $m_T$ be square-free---keeping only that $m_T$ splits into linear factors over $K$---weakens diagonalizability to upper-triangularizability, which the Jordan normal form in #note-ref(<ext3C>, [Part IV's Extended Note on module theory]) refines further.

#definition("Upper-triangular matrix")[
  A square matrix $A = (a_(i j))$ is *upper triangular* if every entry strictly below the diagonal vanishes:
  $
    forall i, j, quad (i > j ==> a_(i j) = 0).
  $
  The matrix of $T$ in the ordered basis $(v_1, dots, v_n)$ is upper triangular precisely when $forall j in {1, dots, n}, thin T v_j in "span"(v_1, dots, v_j)$, that is, when each subspace $U_j = "span"(v_1, dots, v_j)$ is $T$-invariant.
] <co3-def-upper-triangular>

#example([Invariant flags and upper-triangular form])[
  For $T = mat(2, 1; 0, 2)$ on $K^2$, the standard basis satisfies $T e_1 = 2 e_1 in "span"(e_1)$ and $T e_2 = e_1 + 2 e_2 in "span"(e_1, e_2)$, giving the nested invariant chain $0 subset "span"(e_1) subset K^2$ even though $T$ is not diagonalizable. Conversely, the real rotation $R = mat(0, -1; 1, 0)$ of @co3-ex-invariant-subspaces has no $1$-dimensional invariant subspace $U_1 = "span"(v_1)$, so no basis of $RR^2$ can put $R$ into upper-triangular form over $RR$.
] <co3-ex-upper-triangular-flag>

Every single invariant subspace already forces the matrix of $T$ into a block upper-triangular shape separating the action on $U$ from the induced action on $V slash U$.

#proposition("Invariant subspaces give block form")[
  Let $V$ be finite-dimensional, $T : V -> V$ linear, and $U subset.eq V$ a $T$-invariant subspace with $1 <= dim U = k < dim V$. Let $u_1, dots, u_k$ be a basis of $U$, extended to a basis $u_1, dots, u_n$ of $V$. Then the matrix of $T$ in this basis has the block form $mat(A, B; 0, C)$, where $A = [T|_U]$ is the matrix of the restriction and $C$ is the matrix of the operator $overline(T)$ induced by $T$ on $V slash U$ in the basis of the images of $u_(k+1), dots, u_n$.
] <co3-prop-block-form>

#proof[
  Since $T (U) subset.eq U$, the first $k$ columns of the matrix have zeros below row $k$, which is the $0$ block. For $j > k$, invariance of $U$ gives

  $
    T u_j &= sum_(i <= k) c_(i j) u_i \
      &+ sum_(k < i <= n) c_(i j) u_i,
  $

  and the coefficients with $i > k$ are exactly the coordinates of $overline(T) (u_j + U)$ in the basis of images; their matrix is $C$. Nothing here uses an inner product, and nothing uses more than that $U$ is invariant.
]

Iterating @co3-prop-block-form whenever $m_T$ splits into linear factors shrinks the lower-right block step by step until the entire matrix is upper triangular.

#theorem("Triangularization criterion")[
  Let $V$ be a finite-dimensional $K$-vector space with $dim V >= 1$ and $T : V -> V$ linear. Then there is a basis of $V$ in which the matrix of $T$ is upper triangular if and only if the minimal polynomial $m_T$ is a product of linear factors in $K [x]$.
] <co3-thm-triangular>

#proof[
  *Proof strategy.* The forward direction reads off a split annihilating polynomial from the nested invariant subspaces of an upper-triangular basis, while the converse constructs such a basis inductively by splitting off the proper invariant subspace $"im"(T - lambda id)$ and combining upper-triangular bases of that subspace and its quotient.

  *(Only if.)* Suppose the matrix is upper triangular in the basis $(v_1, dots, v_n)$, with diagonal entries $lambda_1, dots, lambda_n$, and put $U_j = "span"(v_1, dots, v_j)$ ($U_0 = 0$). Each $U_j$ is $T$-invariant, and $(T - lambda_j id)(U_j) subset.eq U_(j-1)$, because $T v_j - lambda_j v_j in U_(j-1)$ and $T v_i in U_i subset.eq U_(j-1)$ for $i < j$. Hence the composite $product_(j=1)^n (T - lambda_j id)$ carries $U_n = V$ into $U_0 = 0$, so $p (x) = product_(j=1)^n (x - lambda_j)$ annihilates $T$. By @co3-def-minimal-polynomial, $m_T$ divides $p$, so $m_T$ is a product of linear factors (and $deg m_T <= n$).

  *(If.)* Induct on $n = dim V$, the case $n = 1$ being immediate. Let $lambda$ be a root of $m_T$ and write $m_T = (x - lambda) q$. By minimality $q (T) != 0$, so there is $v$ with $q (T) v != 0$; then $(T - lambda id)(q (T) v) = m_T (T) v = 0$, so $lambda$ is an eigenvalue and $T - lambda id$ is not injective, hence its image $U = "im"(T - lambda id)$ has dimension $< n$. If $T = lambda id$, any basis makes the matrix diagonal (hence upper triangular). Otherwise $U$ is also nonzero, so $1 <= k := dim U < n$. The subspace $U$ is $T$-invariant, since $T$ commutes with $T - lambda id$. The minimal polynomial of $T|_U$ divides $m_T$ because $m_T (T|_U) = 0$, so it splits; by induction $U$ has a basis $u_1, dots, u_k$ making $T|_U$ upper triangular. The induced map $overline(T)$ on $V slash U$ is well defined because $T (U) subset.eq U$, and $m_T (overline(T)) = 0$ because $m_T (T) = 0$; so the minimal polynomial of $overline(T)$ divides $m_T$ and splits, and by induction $V slash U$ has a basis of cosets of vectors $w_(k+1), dots, w_n$ making $overline(T)$ upper triangular. In the basis $(u_1, dots, u_k, w_(k+1), dots, w_n)$ of $V$, @co3-prop-block-form gives the block form $mat(A, B; 0, C)$ with $A$ and $C$ upper triangular, hence an upper-triangular matrix. The induction uses finite dimension twice, on $dim U$ and on $dim (V slash U)$, and the field only through the splitting of $m_T$.
]

Over an algebraically closed field $K$, every nonconstant polynomial splits automatically, so every finite-dimensional operator admits an upper-triangular basis. To track how many times each eigenvalue appears along the diagonal without determinants, we widen each eigenspace to the vectors killed by a high enough power of $T - lambda id_V$.

#definition("Generalized eigenspace")[
  Let $T : V -> V$ be a linear operator on a finite-dimensional $K$-vector space and let $lambda in K$. The *generalized eigenspace* of $T$ for $lambda$ is

  $
    G_lambda = {v in V : exists m >= 1, thin (T - lambda id_V)^m v = 0}.
  $

  Equivalently, $G_lambda = union.big_(m >= 1) "ker"((T - lambda id_V)^m)$ is a $T$-invariant subspace containing $E_lambda$.
] <co3-def-generalized-eigenspace>

#example([Generalized eigenspace of a shear])[
  For $T = mat(2, 1; 0, 2)$ on $K^2$, $T - 2 I = mat(0, 1; 0, 0)$ has $(T - 2 I) e_1 = 0$ and $(T - 2 I)^2 = 0$, so the eigenspace $E_2 = K e_1$ has dimension $1$, while the generalized eigenspace $G_2 = "ker"((T - 2 I)^2) = K^2$ has dimension $2$---matching the two $2$'s on the diagonal of $T$.
] <co3-ex-generalized-eigenspace>

Whenever $m_T$ splits into linear factors over $K$, B#("\u{00E9}")zout's identity splits $V$ into the direct sum of these generalized eigenspaces, generalizing @co3-thm-minimal-polynomial-criterion from square-free to arbitrary split minimal polynomials.

#lemma("Primary splitting for a split minimal polynomial")[
  Let $V$ be finite-dimensional over $K$ ($dim V >= 1$) and let $T : V -> V$ have minimal polynomial $m_T (x) = product_(j=1)^r (x - lambda_j)^(e_j)$ with $lambda_1, dots, lambda_r in K$ distinct and $e_j >= 1$. Then
  $
    V = plus.o_(j=1)^r G_(lambda_j),
  $
  and $G_(lambda_j) = "ker"((T - lambda_j id_V)^(e_j))$ for each $j$.
] <co3-lem-primary-splitting>

#proof[
  *Proof strategy.* Set $q_j = m_T slash (x - lambda_j)^(e_j)$ and apply B#("\u{00E9}")zout's identity in $K[x]$ to write $id_V$ as a sum of operators landing in $"ker"((T - lambda_j id_V)^(e_j))$, while checking directness using the invertibility of $T - lambda_i id_V$ on $G_(lambda_j)$ for $i != j$.

  Put $q_j = m_T slash (x - lambda_j)^(e_j) = product_(i != j) (x - lambda_i)^(e_i)$. Since the $lambda_j$ are distinct, no linear factor $(x - lambda_i)$ divides every $q_j$, so $gcd(q_1, dots, q_r) = 1$ in the PID $K[x]$ (@co3-lem-kx-pid). Hence there exist $a_1, dots, a_r in K[x]$ with $sum_(j=1)^r a_j q_j = 1$, giving $sum_(j=1)^r a_j (T) q_j (T) = id_V$. For any $v in V$, the vector $w_j := a_j (T) q_j (T) v$ satisfies $(T - lambda_j id_V)^(e_j) w_j = a_j (T) m_T (T) v = 0$, so $w_j in "ker"((T - lambda_j id_V)^(e_j)) subset.eq G_(lambda_j)$ and $V = sum_(j=1)^r G_(lambda_j)$.

  To see that the sum is direct and that $G_(lambda_j) = "ker"((T - lambda_j id_V)^(e_j))$, note first that for $i != j$ the operator $T - lambda_i id_V$ is injective on $G_(lambda_j)$: if $(T - lambda_i id_V) u = 0$ with $u in G_(lambda_j)$, then $(T - lambda_j id_V) u = (lambda_i - lambda_j) u$, so $(T - lambda_j id_V)^m u = (lambda_i - lambda_j)^m u$ cannot vanish for any $m >= 1$ unless $u = 0$. Now suppose $sum_(j=1)^r u_j = 0$ with $u_j in G_(lambda_j)$. Fix $k$ and pick $M >= 1$ large enough that $(T - lambda_i id_V)^M u_i = 0$ for all $i != k$. Applying $product_(i != k) (T - lambda_i id_V)^M$ kills every term $i != k$ and leaves $product_(i != k) (T - lambda_i id_V)^M u_k = 0$; repeated injectivity on $G_(lambda_k)$ forces $u_k = 0$. Thus $V = plus.o_(j=1)^r G_(lambda_j)$. Because each $w_j$ already lies in $"ker"((T - lambda_j id_V)^(e_j)) subset.eq G_(lambda_j)$ and the decomposition $v = sum_j w_j$ is unique, taking $v in G_(lambda_j)$ forces $v = w_j in "ker"((T - lambda_j id_V)^(e_j))$.
]

With @co3-lem-primary-splitting in hand, the diagonal multiplicities in any upper-triangular matrix follow directly in Core without invoking determinants or Extended Notes.

#corollary("Triangular form over an algebraically closed field")[
  Let $K$ be algebraically closed, for instance $CC$, let $V$ be finite-dimensional with $dim V >= 1$, and let $T : V -> V$ be linear. Then $T$ has an upper-triangular matrix in some basis, and the diagonal entries of that matrix are the eigenvalues of $T$, each repeated according to the dimension of the corresponding generalized eigenspace.
] <co3-cor-triangular-algclosed>

#proof[
  *Proof strategy.* Over an algebraically closed field, $m_T$ splits completely so @co3-thm-triangular supplies an upper-triangular basis $(v_1, dots, v_n)$ and @co3-lem-primary-splitting decomposes $V = plus.o_lambda G_lambda$. Tracking the image of the invariant flag $U_k = "span"(v_1, dots, v_k)$ under the projection $P_lambda : V -> G_lambda$ shows that $dim P_lambda (U_k)$ increases by $1$ exactly at those indices $k$ whose diagonal entry equals $lambda$.

  Every non-constant polynomial over an algebraically closed field is a product of linear factors, and $m_T$ is non-constant because $1 (T) = id_V != 0$; so @co3-thm-triangular gives a basis $(v_1, dots, v_n)$ in which the matrix of $T$ is upper triangular with diagonal entries $mu_1, dots, mu_n$. For any $sigma in K$, $T - sigma id$ is upper triangular with diagonal entries $mu_i - sigma$, and by back substitution $T - sigma id$ is invertible if and only if $mu_i != sigma$ for all $i$. By @co3-prop-eigenvalue-noninvertible, the eigenvalues of $T$ are precisely the distinct diagonal entries.

  Now fix an eigenvalue $lambda$ and write $V = G_lambda plus.o H_lambda$ via @co3-lem-primary-splitting, where $H_lambda = plus.o_(nu != lambda) G_nu$. Let $P_lambda : V -> G_lambda$ be the linear projection onto $G_lambda$ with kernel $H_lambda$; since $T$ preserves both $G_lambda$ and $H_lambda$, $P_lambda$ commutes with $T$. Put $U_k = "span"(v_1, dots, v_k)$ ($U_0 = 0$) and track $dim P_lambda (U_k)$ from $k = 0$ to $k = n$:

  - If $mu_k = lambda$, then $(T - lambda id_V) v_k in U_(k-1)$. Could $P_lambda (v_k) in P_lambda (U_(k-1))$? If $P_lambda (v_k) = P_lambda (u)$ for some $u in U_(k-1)$, then $w := v_k - u in "ker" P_lambda = H_lambda$, while $(T - lambda id_V) w in U_(k-1) inter H_lambda$ (since both $U_(k-1)$ and $H_lambda$ are $T$-invariant). By the injectivity checked in @co3-lem-primary-splitting, $T - lambda id_V$ is injective on $H_lambda$, hence bijective on the finite-dimensional subspace $U_(k-1) inter H_lambda$. Thus $(T - lambda id_V) w in U_(k-1) inter H_lambda$ forces $w in U_(k-1) inter H_lambda$, contradicting $v_k in.not U_(k-1)$. Hence $P_lambda (v_k) in.not P_lambda (U_(k-1))$ and $dim P_lambda (U_k) = dim P_lambda (U_(k-1)) + 1$.

  - If $mu_k != lambda$, then $(T - mu_k id_V) v_k in U_(k-1)$, so $(T - mu_k id_V)(P_lambda (v_k)) = P_lambda ((T - mu_k id_V) v_k) in P_lambda (U_(k-1))$. On $G_lambda$, the operator $T - mu_k id_V$ is injective (if $(T - mu_k id_V) g = 0$ with $g in G_lambda$, then $(T - lambda id_V) g = (mu_k - lambda) g$, forcing $g = 0$ as in @co3-lem-primary-splitting), hence bijective on the $T$-invariant subspace $P_lambda (U_(k-1))$. Therefore $P_lambda (v_k) in P_lambda (U_(k-1))$ and $dim P_lambda (U_k) = dim P_lambda (U_(k-1))$.

  Since $P_lambda (U_0) = 0$ and $P_lambda (U_n) = P_lambda (V) = G_lambda$, summing the increments shows that the number of diagonal entries $mu_k$ equal to $lambda$ is $dim G_lambda$.
]

The operator $mat(0, 1; 0, 0)$ of @co3-ex-nondiagonalisable separates @co3-thm-triangular from @co3-thm-minimal-polynomial-criterion: its minimal polynomial $x^2$ splits into linear factors, so it is upper triangular, but it is not square-free, so it cannot be diagonalized.

== Inner Product Spaces, Orthogonality and Adjoints <co3-sec-inner>

Up to this point $K$ could be any field, and coordinates could be skewed at arbitrary angles. Equipping a real or complex vector space with an inner product restores lengths and angles, singles out a canonical orthogonal complement $U^perp$ for every subspace $U$, and pairs every operator $T$ with an adjoint $T^*$.

#recall("Complex conjugation for lengths in CC")[
  Over $RR$, $x^2 >= 0$ with equality iff $x = 0$; over $CC$, $z^2$ can be negative (as $i^2 = -1$), whereas $|z|^2 = z overline(z) >= 0$ with equality iff $z = 0$. Conjugate symmetry $lr(chevron.l u, v chevron.r) = overline(lr(chevron.l v, u chevron.r))$ makes $lr(chevron.l v, v chevron.r)$ real and turns linearity in the first slot into conjugate-linearity in the second. Positivity for $v != 0$ is a separate axiom.
]

#definition("Inner product space")[
  Let $K$ be $RR$ or $CC$ and $V$ a $K$-vector space. An *inner product* is a map $lr(chevron.l  dot.c, dot.c  chevron.r) : V times V -> K$ that is linear in the first variable, conjugate-symmetric, and positive definite: for all $u, u', v in V$ and $c in K$,
  $
    lr(chevron.l u + u', v chevron.r) &= lr(chevron.l u, v chevron.r) + lr(chevron.l u', v chevron.r), & quad lr(chevron.l c u, v chevron.r) &= c lr(chevron.l u, v chevron.r), \
    lr(chevron.l u, v chevron.r) &= overline(lr(chevron.l v, u chevron.r)), & quad v != 0 &==> lr(chevron.l v, v chevron.r) > 0.
  $
  The *norm* is $norm(v) = sqrt(lr(chevron.l  v, v  chevron.r))$, and $u, v$ are *orthogonal*, written $u perp v$, when $lr(chevron.l  u, v  chevron.r) = 0$.
] <co3-def-inner-product>

#example([Standard inner products, integral inner products, and an indefinite non-example])[
  (a) On $RR^n$, $lr(chevron.l x, y chevron.r) = sum_(i=1)^n x_i y_i$ is the Euclidean dot product; on $CC^n$, $lr(chevron.l z, w chevron.r) = sum_(i=1)^n z_i overline(w_i)$ is the standard Hermitian inner product (conjugating the second factor ensures $lr(chevron.l z, z chevron.r) = sum |z_i|^2 >= 0$).

  (b) On the space $P_2$ of complex polynomials of degree at most $2$, $lr(chevron.l p, q chevron.r) = integral_0^1 p(t) overline(q(t)) dif t$ defines a genuine inner product: linearity in $p$ and conjugate symmetry are immediate, and if $integral_0^1 |p(t)|^2 dif t = 0$ with $|p(t)|^2 >= 0$ continuous, then $p$ vanishes identically on $[0, 1]$, hence $p = 0$.

  (c) Dropping positive definiteness breaks the geometry: on $RR^2$, the bilinear form $B((x_1, x_2), (y_1, y_2)) = x_1 y_1 - x_2 y_2$ satisfies $B((1, 1), (1, 1)) = 0$ for the nonzero vector $(1, 1)$, so $norm(dot.c)$ cannot be defined and Cauchy--Schwarz below fails (take $u = (1, 1)$ and $v = (1, 0)$, giving $|B(u, v)| = 1 > sqrt(B(u, u) B(v, v)) = 0$).
] <co3-ex-inner-products>

Positive definiteness forces the fundamental inequality bounding inner products by norms.

#theorem("Cauchy--Schwarz")[
  Let $V$ be an inner product space over $RR$ or $CC$ and $u, v in V$. Then

  $
    |lr(chevron.l  u, v  chevron.r)| <= norm(u) norm(v),
  $
  with equality if and only if one of $u, v$ is a scalar multiple of the other.
] <co3-thm-cauchy-schwarz>

#proof[
  *Proof strategy.* Subtract from $u$ its component along $v$ to obtain a vector $w$ orthogonal to $v$; expanding $0 <= norm(w)^2$ isolates $norm(u)^2 - |lr(chevron.l u, v chevron.r)|^2 slash norm(v)^2 >= 0$.

  If $v = 0$ both sides are $0$. Otherwise put $w = u - (lr(chevron.l  u, v  chevron.r) slash lr(chevron.l  v, v  chevron.r)) v$. Then $lr(chevron.l  w, v  chevron.r) = lr(chevron.l  u, v  chevron.r) - (lr(chevron.l  u, v  chevron.r) slash lr(chevron.l  v, v  chevron.r)) lr(chevron.l  v, v  chevron.r) = 0$, so

  $
    lr(chevron.l  w, w  chevron.r) &= lr(chevron.l  w, u  chevron.r) \
      &= lr(chevron.l  u, u  chevron.r) - (lr(chevron.l  u, v  chevron.r) slash lr(chevron.l  v, v  chevron.r)) lr(chevron.l  v, u  chevron.r) \
      &= norm(u)^2 - |lr(chevron.l  u, v  chevron.r)|^2 slash norm(v)^2,
  $
  and $lr(chevron.l  w, w  chevron.r) >= 0$ gives the inequality. Equality forces $lr(chevron.l  w, w  chevron.r) = 0$, hence $w = 0$ by positive definiteness and $u$ is a multiple of $v$.
]

Expanding $norm(u + v)^2$ converts Cauchy--Schwarz directly into the triangle inequality and the Pythagorean theorem.

#corollary("Triangle inequality and Pythagoras")[
  Let $V$ be an inner product space over $RR$ or $CC$ and $u, v in V$. Then

  $
    norm(u + v) <= norm(u) + norm(v),
  $
  with equality only when one of $u, v$ is a non-negative real multiple of the other; and if $u perp v$ then $norm(u + v)^2 = norm(u)^2 + norm(v)^2$.
] <co3-cor-triangle-pythagoras>

#proof[
  Expand:

  $
    norm(u + v)^2 &= norm(u)^2 + lr(chevron.l  u, v  chevron.r) + lr(chevron.l  v, u  chevron.r) + norm(v)^2 \
      &= norm(u)^2 + 2 "Re"lr(chevron.l  u, v  chevron.r) + norm(v)^2.
  $

  Since $"Re"lr(chevron.l  u, v  chevron.r) <= |lr(chevron.l  u, v  chevron.r)| <= norm(u) norm(v)$ by @co3-thm-cauchy-schwarz, the right side is at most $(norm(u) + norm(v))^2$, and taking square roots gives the inequality. Equality in the middle step forces $"Re"lr(chevron.l  u, v  chevron.r) = norm(u) norm(v)$, which is the equality case of Cauchy--Schwarz with non-negative real ratio. When $lr(chevron.l  u, v  chevron.r) = 0$ the cross terms vanish and the second identity is the same expansion.
]

Just as a basis allows unique coordinate expansions, an orthonormal basis makes those coordinates computable instantaneously by taking inner products.

#definition("Orthonormal family")[
  A family $(e_1, dots, e_k)$ in an inner product space $V$ is *orthonormal* if its elements are pairwise orthogonal unit vectors:
  $
    forall i, j in {1, dots, k}, quad lr(chevron.l e_i, e_j chevron.r) = delta_(i j).
  $
  An *orthonormal basis* of $V$ is an orthonormal family that is a basis; when $dim V = n$, every $v in V$ expands as $v = sum_(i=1)^n lr(chevron.l v, e_i chevron.r) e_i$.
] <co3-def-orthonormal>

#example([Coordinates in an orthonormal basis versus a skewed basis])[
  In $RR^2$ with the Euclidean inner product, the vectors $e_1 = (3 slash 5, 4 slash 5)$ and $e_2 = (-4 slash 5, 3 slash 5)$ form an orthonormal basis; the coordinates of $v = (1, 0)$ are simply $lr(chevron.l v, e_1 chevron.r) = 3 slash 5$ and $lr(chevron.l v, e_2 chevron.r) = -4 slash 5$. By contrast, in the non-orthogonal basis $((1, 0), (1, 1))$, $(1, 0)$ has first coordinate $1$ even though $lr(chevron.l (1, 0), (1, 1) chevron.r) != 0$.
] <co3-ex-orthonormal-coords>

Gram--Schmidt turns any linearly independent list into an orthonormal list spanning the exact same nested flag of subspaces.

#theorem("Gram--Schmidt")[
  Let $v_1, dots, v_m$ be linearly independent in an inner product space $V$. Then there are orthonormal $e_1, dots, e_m$ with $"span"(e_1, dots, e_k) = "span"(v_1, dots, v_k)$ for every $k$.
] <co3-thm-gram-schmidt>

#proof[
  *Proof strategy.* Build $e_k$ inductively by subtracting from $v_k$ its orthogonal projections along $e_1, dots, e_(k-1)$ and normalizing the nonzero remainder.

  Induct on $k$. Put $e_1 = v_1 slash norm(v_1)$, which is defined because $v_1 != 0$ and has norm $1$. Given $e_1, dots, e_(k-1)$, put

  $
    u_k = v_k - sum_(j < k) lr(chevron.l  v_k, e_j  chevron.r) e_j
  $

  and $e_k = u_k slash norm(u_k)$. Then $u_k != 0$: if it were $0$, then $v_k$ would lie in $"span"(e_1, dots, e_(k-1)) = "span"(v_1, dots, v_(k-1))$, contradicting independence. And $lr(chevron.l  u_k, e_j  chevron.r) = lr(chevron.l  v_k, e_j  chevron.r) - lr(chevron.l  v_k, e_j  chevron.r) = 0$ for $j < k$, so $e_k$ is orthogonal to the earlier vectors; the spans agree at each step because $v_k$ and $u_k$ differ by an element of the previous span. The induction is finite, and each division by $norm(u_k)$ uses that the inner product is positive definite.
]

#example([Gram--Schmidt in $RR^3$])[
  Apply the algorithm to $v_1 = (1, 1, 0)$, $v_2 = (1, 0, 1)$, $v_3 = (0, 1, 1)$ with the standard inner product. First $norm(v_1) = sqrt(2)$, so $e_1 = (1, 1, 0) slash sqrt(2)$. Next $lr(chevron.l  v_2, e_1  chevron.r) = 1 slash sqrt(2)$, so

  $
    u_2 = (1, 0, 1) - (1 slash 2)(1, 1, 0) = (1 slash 2, -1 slash 2, 1)
  $

  of norm $sqrt(3 slash 2)$, giving $e_2 = (1, -1, 2) slash sqrt(6)$. Finally $lr(chevron.l  v_3, e_1  chevron.r) = 1 slash sqrt(2)$ and $lr(chevron.l  v_3, e_2  chevron.r) = 1 slash sqrt(6)$, so

  $
    u_3 &= (0, 1, 1) - (1 slash 2)(1, 1, 0) \
      &- (1 slash 6)(1, -1, 2) \
      &= (-2 slash 3, 2 slash 3, 2 slash 3),
  $

  of norm $2 slash sqrt(3)$, and $e_3 = (-1, 1, 1) slash sqrt(3)$. Each $e_i$ has norm $1$ and the three are pairwise orthogonal, so they form an orthonormal basis. The computation is finite and uses only inner products and square roots of positive numbers, which is exactly what the theorem asserts.
] <co3-ex-gram-schmidt>

While a subspace $U$ may admit many vector-space complements, in finite dimension an inner product picks out the unique complement perpendicular to $U$.

#theorem("Orthogonal decomposition")[
  Let $V$ be a finite-dimensional inner product space and $U subset.eq V$ a subspace. Then $V = U plus.o U^perp$, where
  $
    U^perp = {v in V : forall u in U, thin lr(chevron.l v, u chevron.r) = 0}.
  $
] <co3-thm-orthogonal-decomposition>

#proof[
  *Proof strategy.* Positive definiteness makes $U inter U^perp = 0$, while projecting onto an orthonormal basis of $U$ (supplied by @co3-thm-gram-schmidt) splits every $v in V$ into $u in U$ plus an orthogonal remainder $w in U^perp$.

  $U inter U^perp = 0$ because $v in U inter U^perp$ satisfies $lr(chevron.l  v, v  chevron.r) = 0$, forcing $v = 0$. For the sum, take an orthonormal basis $e_1, dots, e_k$ of $U$, which exists by @co3-thm-gram-schmidt applied to a basis of $U$. For $v in V$ put

  $
    u = sum_i lr(chevron.l  v, e_i  chevron.r) e_i
  $

  and $w = v - u$. Then $lr(chevron.l  w, e_j  chevron.r) = lr(chevron.l  v, e_j  chevron.r) - lr(chevron.l  v, e_j  chevron.r) = 0$ for every $j$, so $w perp U$ and $v = u + w$. Finite dimension enters in the existence of the orthonormal basis of $U$ and in the fact that the sum $sum_i$ is finite.
]

In the same way, an inner product translates any linear map $T : V -> W$ from the first slot of the inner product to the second, defining a unique linear partner $T^* : W -> V$.

#theorem("Existence and uniqueness of the adjoint")[
  Let $V, W$ be finite-dimensional inner product spaces over $K = RR$ or $CC$ and $T : V -> W$ linear. There is a unique linear $T^* : W -> V$ satisfying
  $
    forall v in V, forall w in W, quad lr(chevron.l T v, w chevron.r) = lr(chevron.l v, T^* w chevron.r).
  $
] <co3-thm-adjoint-exists>

#proof[
  *Proof strategy.* Fix an orthonormal basis $(e_1, dots, e_n)$ of $V$ and define $T^* w$ directly by the coordinate formula whose $e_i$-coefficient is $lr(chevron.l w, T e_i chevron.r)$; positive definiteness forces uniqueness.

  *Existence.* Let $e_1, dots, e_n$ be an orthonormal basis of $V$, which exists by @co3-thm-gram-schmidt. Define

  $
    T^* (w) = sum_i lr(chevron.l  w, T e_i  chevron.r) e_i.
  $

  This is linear in $w$ because the inner product is linear in the first variable. For any $v in V$ we have

  $
    v = sum_i lr(chevron.l  v, e_i  chevron.r) e_i,
  $

  and

  $
    T v = sum_i lr(chevron.l  v, e_i  chevron.r) T e_i.
  $

  Therefore

  $
    lr(chevron.l  T v, w  chevron.r) &= sum_i lr(chevron.l  v, e_i  chevron.r) lr(chevron.l  T e_i, w  chevron.r) \
      &= sum_i lr(chevron.l  v, lr(chevron.l  w, T e_i  chevron.r) e_i  chevron.r) \
      &= lr(chevron.l  v, T^* w  chevron.r).
  $

  *Uniqueness.* If $S$ is another adjoint then $lr(chevron.l  v, (T^* - S) w  chevron.r) = 0$ for all $v$, in particular for $v = (T^* - S) w$, so $norm((T^* - S) w) = 0$ and $S = T^*$. The existence proof uses the orthonormal basis of $V$, hence finite dimension; positive definiteness gives uniqueness.
]

Computed in *orthonormal* bases, the matrix of $T^*$ is the conjugate transpose of the matrix of $T$---the sesquilinear analogue of @co3-proposition-dual-transpose.

#proposition("The matrix of the adjoint is the conjugate transpose")[
  Let $V, W$ be finite-dimensional inner product spaces over $RR$ or $CC$, let $B = (e_1, dots, e_n)$ and $C = (f_1, dots, f_m)$ be *orthonormal* bases, and let $T : V -> W$ with matrix $A = [T]_C^B$. On each basis vector,

  $
    T e_j = sum_i a_(i j) f_i.
  $

  Then $[T^*]_B^C$ has $(i, j)$ entry $overline(a_(j i))$: over $RR$ it is the transpose, over $CC$ the conjugate transpose.
] <co3-prop-adjoint-matrix>

#proof[
  Write

  $
    T^* f_j = sum_i b_(i j) e_i.
  $

  Evaluating $lr(chevron.l  T e_k, f_j  chevron.r) = lr(chevron.l  e_k, T^* f_j  chevron.r)$ gives $a_(j k) = overline(b_(k j))$, that is $b_(k j) = overline(a_(j k))$, so $b_(i j) = overline(a_(j i))$. Both sides are computed in orthonormal bases, which is what turns the inner product into the standard one on coordinates; in a non-orthonormal basis the formula can fail. Compare @co3-proposition-dual-transpose: the dual map is the transpose with no conjugate, because the dual pairing is bilinear rather than sesquilinear, and no inner product is involved there.
]

#example([Why conjugate transpose fails in a non-orthonormal basis])[
  Equip $RR^2$ with the standard dot product and take the non-orthonormal basis $B = ((1, 0), (1, 1))$. Let $T$ be the orthogonal projection onto $RR e_1$, $T(x, y) = (x, 0)$, which equals its own adjoint ($T^* = T$ in the standard inner product). Yet $[T]_B = mat(1, 1; 0, 0)$ is not symmetric, so $[T]_B^T != [T^*]_B$: the conjugate-transpose rule of @co3-prop-adjoint-matrix can fail without orthonormal bases.
] <co3-ex-adjoint-nonorthonormal>

Comparing an operator with its adjoint isolates the two operator classes that possess orthonormal eigenbases over $RR$ and $CC$ respectively.

#definition("Self-adjoint and normal operators")[
  Let $V$ be a finite-dimensional inner product space and $T : V -> V$ linear. Then $T$ is *self-adjoint* if $T^* = T$ and *normal* if $T^* T = T T^*$. Self-adjoint operators are automatically normal.
] <co3-def-self-adjoint-normal>

#example([Self-adjoint, normal non-self-adjoint, and non-normal matrices])[
  In an orthonormal basis: (a) $mat(2, 1; 1, 2)$ over $RR$ and $mat(1, i; -i, 1)$ over $CC$ equal their own conjugate transposes, so both are self-adjoint; (b) $R = mat(0, -1; 1, 0)$ satisfies $R^T = -R != R$ while $R^T R = I = R R^T$, so $R$ is normal without being self-adjoint; (c) $A = mat(1, 1; 0, 2)$ satisfies $A^T A = mat(1, 1; 1, 5) != mat(2, 2; 2, 4) = A A^T$, so $A$ is diagonalizable yet not normal.
] <co3-ex-self-adjoint-normal>

Alongside self-adjoint operators stand orthogonal projections, which extract the $U$-summand of @co3-thm-orthogonal-decomposition and form the building blocks of spectral decompositions.

#definition("Orthogonal projection")[
  Let $V$ be a finite-dimensional inner product space and $U subset.eq V$ a subspace. By @co3-thm-orthogonal-decomposition every $v in V$ is uniquely $v = u + w$ with $u in U$ and $w in U^perp$; the *orthogonal projection onto $U$* is the map $P_U : V -> V$ sending $v$ to $u$.
] <co3-def-orthogonal-projection>

#proposition("Orthogonal projections are self-adjoint idempotents")[
  Let $V$ be a finite-dimensional inner product space and $U subset.eq V$. Then $P_U$ is linear, $P_U^2 = P_U$, $"im" P_U = U$, $"ker" P_U = U^perp$, and $P_U$ is self-adjoint. Conversely, if $P : V -> V$ is linear with $P^2 = P$ and $P^* = P$, then $P = P_("im" P)$.
] <co3-prop-orthogonal-projection>

#proof[
  *Proof strategy.* Unpack the unique splitting $v = u + w$ ($u in U$, $w in U^perp$) for linearity, idempotence, and symmetry under the inner product; conversely, use $P^2 = P$ to split $V = "im" P plus.o "ker" P$ and $P^* = P$ to make those summands orthogonal.

  Write $v = u + w$ with $u in U$, $w in U^perp$; then $P_U v = u$. Linearity follows from the uniqueness of the decomposition applied to $v + v'$ and to $lambda v$. Idempotence holds because $u in U$ has decomposition $u + 0$, so $P_U (u) = u$, and the kernel and image are as claimed because $w in U^perp$ exactly when the $U$-component vanishes. For self-adjointness, $lr(chevron.l  P_U v, v' chevron.r) = lr(chevron.l  u, u' + w' chevron.r) = lr(chevron.l  u, u' chevron.r)$ and $lr(chevron.l  v, P_U v' chevron.r) = lr(chevron.l  u + w, u' chevron.r) = lr(chevron.l  u, u' chevron.r)$ since $w, w' perp U$. For the converse, put $U = "im" P$; then $P$ fixes every $P x in U$, and splitting $v = P v + (id - P) v$ gives
  $
    P(id - P) v = (P - P^2) v = 0,
  $
  so $V = U + "ker" P$. For $u = P x in U$ and $w in "ker" P$,
  $
    lr(chevron.l u, w chevron.r) &= lr(chevron.l P x, w chevron.r) = lr(chevron.l x, P^* w chevron.r) \
      &= lr(chevron.l x, P w chevron.r) = 0,
  $
  so $"ker" P subset.eq U^perp$ and hence $P = P_U$.
]

#example([Orthogonal versus oblique idempotent projections])[
  On $RR^2$ with the standard inner product, $P = mat(1, 0; 0, 0)$ satisfies $P^2 = P$ and $P^T = P$, so it is the orthogonal projection onto $RR e_1$ along $RR e_2$. By contrast, $Q = mat(1, 1; 0, 0)$ still satisfies $Q^2 = Q$ with image $RR e_1$, yet $Q^T != Q$: its kernel $RR(1, -1)$ is not orthogonal to $RR e_1$, so $Q$ is an oblique projection rather than an orthogonal one.
] <co3-ex-orthogonal-vs-oblique>

== Spectral Theorems and Their Hypotheses <co3-sec-spectral>

We now establish the main structure theorems for operators on finite-dimensional inner product spaces, beginning with the symmetry properties of eigenvalues of a self-adjoint operator.

#proposition("Eigenvalues of a self-adjoint operator are real")[
  Let $V$ be a finite-dimensional inner product space over $CC$ and $T$ self-adjoint. Then every eigenvalue of $T$ is real, and eigenvectors for distinct eigenvalues are orthogonal.
] <co3-prop-selfadjoint-eigenvalues>

#proof[
  If $T v = lambda v$ with $v != 0$ then

  $
    lambda lr(chevron.l  v, v  chevron.r) &= lr(chevron.l  T v, v  chevron.r) \
      &= lr(chevron.l  v, T v  chevron.r) \
      &= overline(lambda) lr(chevron.l  v, v  chevron.r).
  $

  Since $lr(chevron.l v, v chevron.r) > 0$, $lambda = overline(lambda)$. If also $T w = mu w$ with $lambda != mu$, then (using $mu = overline(mu)$)

  $
    lambda lr(chevron.l  v, w  chevron.r) &= lr(chevron.l  T v, w  chevron.r) \
      &= lr(chevron.l  v, T w  chevron.r) \
      &= overline(mu) lr(chevron.l  v, w  chevron.r) \
      &= mu lr(chevron.l  v, w  chevron.r).
  $

  Hence $(lambda - mu) lr(chevron.l  v, w  chevron.r) = 0$ and $lr(chevron.l  v, w  chevron.r) = 0$.
]

Over $RR$, we cannot appeal to @co3-thm-eigenvalue-exists because $RR$ is not algebraically closed. Instead, self-adjointness rules out every irreducible quadratic factor $x^2 + a x + b$ ($a^2 - 4 b < 0$) of the minimal polynomial by showing $T^2 + a T + b id$ is strictly positive definite, forcing a real root.

#theorem("Real spectral theorem")[
  Let $V$ be a finite-dimensional real inner product space and $T : V -> V$ self-adjoint. Then $V$ has an orthonormal basis consisting of eigenvectors of $T$.
] <co3-thm-spectral-real>

#proof[
  *Proof strategy.* Show first that the minimal polynomial $m_T$ must have a real root because any irreducible quadratic factor $q(x) = x^2 + a x + b$ makes $lr(chevron.l q(T) v, v chevron.r) > 0$ for $v != 0$, making $q(T)$ invertible and contradicting minimality. Once a unit eigenvector $u$ is found, self-adjointness makes $u^perp$ $T$-invariant, and induction on $dim V$ finishes.

  *Step 1: $T$ has a real eigenvalue.* If $dim V = 0$ the empty basis suffices; assume $dim V >= 1$. Let $m_T$ be the minimal polynomial of @co3-def-minimal-polynomial, a real polynomial, and suppose it has no real root. Then over $RR$ it has an irreducible quadratic factor $q (x) = x^2 + a x + b$ with $a^2 - 4 b < 0$. For every $v != 0$,
  $
    lr(chevron.l  q (T) v, v  chevron.r) &= lr(chevron.l  T^2 v, v  chevron.r) + a lr(chevron.l  T v, v  chevron.r) + b lr(chevron.l  v, v  chevron.r) \
      &= norm(T v)^2 + a lr(chevron.l  T v, v  chevron.r) + b norm(v)^2,
  $
  using $lr(chevron.l  T^2 v, v  chevron.r) = lr(chevron.l  T v, T v  chevron.r)$ and $lr(chevron.l  T v, v  chevron.r) = lr(chevron.l  v, T v  chevron.r)$, both consequences of self-adjointness. By Cauchy--Schwarz (@co3-thm-cauchy-schwarz), $|lr(chevron.l T v, v chevron.r)| <= norm(T v) norm(v)$, so completing the square gives
  $
    norm(T v)^2 + a lr(chevron.l  T v, v  chevron.r) + b norm(v)^2 &>= norm(T v)^2 - |a| norm(T v) norm(v) + b norm(v)^2 \
      &= (norm(T v) - |a| norm(v) slash 2)^2 + (b - a^2 slash 4) norm(v)^2 \
      &> 0,
  $
  so $q (T) v != 0$ for all $v != 0$: the operator $q (T)$ is injective, hence invertible in finite dimension (@co3-thm-rank-nullity). Writing $m_T = q r$ for some real $r$ with $deg r < deg m_T$, $0 = m_T (T) = q (T) r (T)$ forces $r (T) = 0$, contradicting the minimality of $m_T$. So $m_T$ has a real root $lambda$, and writing $m_T = (x - lambda) s$ gives a nonzero vector in $"im" s(T)$, which is an eigenvector of $T$ with eigenvalue $lambda$.

  *Step 2: induction on $dim V$.* Let $u$ be a unit eigenvector with real eigenvalue $lambda$, and $U = "span"(u)$. For $w in U^perp$, $lr(chevron.l  T w, u  chevron.r) = lr(chevron.l  w, T u  chevron.r) = lambda lr(chevron.l  w, u  chevron.r) = 0$, so $U^perp$ is $T$-invariant, and $T|_(U^perp)$ is self-adjoint because $lr(chevron.l  T w, w' chevron.r) = lr(chevron.l  w, T w' chevron.r)$ holds in $V$. By induction $U^perp$ has an orthonormal basis of eigenvectors, and adjoining $u$ gives one of $V$ (since $V = U plus.o U^perp$ by @co3-thm-orthogonal-decomposition). Finite dimension is used in Step 1 twice (existence of $m_T$ and injective-implies-invertible) and in Step 2 to induct.
]

Over $CC$, @co3-thm-eigenvalue-exists already grants an eigenvalue; weakening self-adjointness to normality preserves orthogonality of eigenspaces because a normal operator and its adjoint share eigenvectors with conjugate eigenvalues.

#theorem("Complex spectral theorem")[
  Let $V$ be a finite-dimensional complex inner product space and $T : V -> V$ normal. Then $V$ has an orthonormal basis consisting of eigenvectors of $T$.
] <co3-thm-spectral-complex>

#proof[
  *Proof strategy.* Show that for a normal operator $S$, $norm(S^* w) = norm(S w)$; applied to $S = T - lambda id$, this proves that any eigenvector $v$ of $T$ for $lambda$ is also an eigenvector of $T^*$ for $overline(lambda)$, which forces $E_lambda^perp$ to be invariant under both $T$ and $T^*$ so induction on $dim V$ applies.

  *Step 1: $T$ and $T^*$ share eigenvectors with conjugate eigenvalues.* If $T$ is normal and $T v = lambda v$, then $(T - lambda id) v = 0$, and $S := T - lambda id$ is normal because $(T - lambda id)^* = T^* - overline(lambda) id$ commutes with $T - lambda id$. For any normal $S$ and $w in V$,

  $
    norm(S^* w)^2 &= lr(chevron.l S^* w, S^* w chevron.r) = lr(chevron.l  S S^* w, w  chevron.r) \
      &= lr(chevron.l  S^* S w, w  chevron.r) = lr(chevron.l S w, S w chevron.r) \
      &= norm(S w)^2.
  $

  Setting $w = v$ gives $norm((T - lambda id)^* v) = norm((T - lambda id) v) = 0$, that is $T^* v = overline(lambda) v$.

  *Step 2: induction on $dim V$.* If $dim V = 0$ the empty basis suffices; for $dim V >= 1$, over $CC$ the operator $T$ has an eigenvalue $lambda$ by @co3-thm-eigenvalue-exists. Let $U = E_lambda$ be its eigenspace ($dim U >= 1$). For $w in U^perp$ and $u in U$, Step 1 gives $T^* u = overline(lambda) u$, so

  $
    lr(chevron.l  T w, u  chevron.r) &= lr(chevron.l  w, T^* u  chevron.r) \
      &= lr(chevron.l  w, overline(lambda) u  chevron.r) \
      &= lambda lr(chevron.l  w, u  chevron.r) \
      &= 0,
  $

  showing that $U^perp$ is $T$-invariant. Likewise $lr(chevron.l T^* w, u chevron.r) = lr(chevron.l w, T u chevron.r) = overline(lambda) lr(chevron.l w, u chevron.r) = 0$, so $U^perp$ is $T^*$-invariant as well, making $(T|_(U^perp))^* = (T^*)|_(U^perp)$, and thus $T|_(U^perp)$ is normal. By induction $U^perp$ has an orthonormal basis of eigenvectors, and adjoining an orthonormal basis of $U$ (from @co3-thm-gram-schmidt) yields an orthonormal eigenbasis of $V = U plus.o U^perp$.
]

Translating @co3-thm-spectral-real and @co3-thm-spectral-complex into the orthogonal projections of @co3-prop-orthogonal-projection expresses $T$ canonically as a weighted sum of pairwise orthogonal projections.

#theorem("Spectral resolution")[
  Let $V$ be finite-dimensional ($dim V >= 1$), over $RR$ with $T$ self-adjoint or over $CC$ with $T$ normal, and let $lambda_1, dots, lambda_r$ be the distinct eigenvalues of $T$. With $P_i = P_(E_(lambda_i))$ the orthogonal projection onto the eigenspace,
  $
    T &= sum_i lambda_i P_i, \
    P_i P_j &= 0 quad (i != j), \
    sum_i P_i &= id_V,
  $
  and each $P_i$ is self-adjoint and nonzero.
] <co3-thm-spectral-resolution>

#proof[
  *Proof strategy.* Group an orthonormal eigenbasis from @co3-thm-spectral-real or @co3-thm-spectral-complex by eigenvalue to see that the eigenspaces $E_(lambda_i)$ are mutually orthogonal and span $V$, then verify the three identities on vectors decomposed along $V = plus.o_i E_(lambda_i)$.

  By @co3-thm-spectral-real or @co3-thm-spectral-complex, $V$ has an orthonormal basis of eigenvectors of $T$; grouping those basis vectors by eigenvalue shows that the distinct eigenspaces $E_(lambda_1), dots, E_(lambda_r)$ are pairwise orthogonal and span $V$, so $V = plus.o_(i=1)^r E_(lambda_i)$ with $E_(lambda_i)^perp = plus.o_(j != i) E_(lambda_j)$. By @co3-prop-orthogonal-projection, each $P_i$ is self-adjoint, nonzero (as $E_(lambda_i) != 0$), kills $E_(lambda_j)$ for $j != i$, and fixes $E_(lambda_i)$. Hence $P_i P_j = 0$ for $i != j$, and on any vector $v = sum_j u_j$ ($u_j in E_(lambda_j)$) we have $sum_i P_i v = sum_i u_i = v$ and

  $
    T v &= sum_i lambda_i u_i = sum_i lambda_i P_i v,
  $

  proving $sum_i P_i = id_V$ and $T = sum_i lambda_i P_i$.
]

Each spectral hypothesis is sharp: over $RR$, normality alone does not produce real eigenvalues, and diagonalizability alone does not make eigenvectors orthogonal.

#example([A normal operator over $RR$ that is not self-adjoint])[
  Let $R : RR^2 -> RR^2$ be rotation by $90 degree$, with matrix $mat(0, -1; 1, 0)$. Then $R^T R = I = R R^T$, so $R$ is normal, but $R^T = -R != R$, so $R$ is not self-adjoint. It has no real eigenvalue, since $R (x, y) = (-y, x)$ is never a real multiple of $(x, y) != 0$. Over $CC$ it has eigenvalues $plus.minus i$ with eigenvectors $(1, -i)$ and $(1, i)$, which are orthogonal under the Hermitian inner product, and the complex spectral theorem applies. The real spectral theorem does not: it needs self-adjointness, not merely normality.
] <co3-ex-rotation>

#example("Distinct eigenvalues do not give orthogonal eigenvectors")[
  Let $A = mat(1, 1; 0, 2)$ acting on $RR^2$ with the standard inner product. Its eigenvalues $1$ and $2$ are distinct, so it is diagonalizable by @co3-thm-diagonalisable-criterion; eigenvectors are $(1, 0)$ for $1$ and $(1, 1)$ for $2$, and $lr(chevron.l (1,0), (1,1) chevron.r) = 1 != 0$. As checked in @co3-ex-self-adjoint-normal, the operator is not normal: $A A^T != A^T A$. So an orthonormal basis of eigenvectors is a property of normal operators, not of diagonalizable ones.
] <co3-ex-nonnormal>

Even for a rectangular linear map $T : V -> W$ between two different inner product spaces, the composite $T^* T : V -> V$ is a self-adjoint operator on $V$ whose real eigenvalues measure how much $T$ stretches orthogonal directions.

#definition("Singular values")[
  Let $V, W$ be finite-dimensional inner product spaces over $RR$ or $CC$ ($dim V = n$) and let $T : V -> W$ be linear. Since $(T^* T)^* = T^* T$ and $lr(chevron.l T^* T v, v chevron.r) = norm(T v)^2 >= 0$, every eigenvalue $lambda_i$ of $T^* T$ is real and non-negative (taking real part or using @co3-thm-spectral-real / @co3-thm-spectral-complex). The *singular values* of $T$ are the non-negative square roots $sigma_i = sqrt(lambda_i)$ ($1 <= i <= n$), counted with eigenspace multiplicity.
] <co3-def-singular-values>

#example([Singular values versus eigenvalues])[
  For $A = mat(1, 1; 0, 2)$ of @co3-ex-nonnormal, the eigenvalues are $1$ and $2$, whereas $A^T A = mat(1, 1; 1, 5)$ is symmetric with eigenvalues $3 plus.minus sqrt(5)$, so the singular values are $sqrt(3 + sqrt(5))$ and $sqrt(3 - sqrt(5))$. For a square normal operator, the singular values are the absolute values of its eigenvalues, counted with multiplicity (using the complexification for a real operator). For a non-normal operator the two multisets need not agree; a rectangular map has singular values but no eigenvalues of its own.
] <co3-ex-singular-values>

#remark("Symmetry and positivity behind the spectral theorems")[
  Each spectral result turns algebraic symmetry into geometric orthogonality: self-adjointness forces $lr(chevron.l T v, v chevron.r)$ to be real (ruling out irreducible real quadratics and forcing real eigenvalues), while over $CC$, normality makes $T$ and $T^*$ share eigenvectors with conjugate eigenvalues without forcing those eigenvalues to be real (for example, $T = i id_V$).
]

== The Hypotheses Ledger <co3-sec-ledger>

Every theorem in this chapter rests on an exact subset of the three standing axes: finite dimension, scalar field assumptions, and an inner product.

#block(width: 100%, above: 0.9em, below: 1.1em)[
  #set text(size: 9pt)
  #set table.cell(breakable: false)
  #table(
    columns: (2.5fr, 1.1fr, 1.3fr, 1.1fr),
    inset: 4.5pt,
    align: left,
    table.header([*Result*], [*Finite dimension*], [*Field of scalars*], [*Inner product*]),
    [Matrix of the composite, @co3-prop-matrix-composite], [needed for the bases to be finite], [commutative ring], [no],
    [Change of basis, @co3-thm-change-of-basis], [yes], [any field], [no],
    [Dual matrix is the transpose, @co3-proposition-dual-transpose], [yes], [any field], [no],
    [Eigenvalue existence, @co3-thm-eigenvalue-exists], [yes], [algebraically closed], [no],
    [Diagonalization criterion, @co3-thm-diagonalisable-criterion], [yes], [any field], [no],
    [Minimal polynomial criterion, @co3-thm-minimal-polynomial-criterion], [yes], [must split in $K$], [no],
    [Upper-triangular form, @co3-thm-triangular], [yes], [must split in $K$], [no],
    [Cauchy--Schwarz, @co3-thm-cauchy-schwarz], [no], [$RR$ or $CC$], [yes],
    [Triangle inequality, @co3-cor-triangle-pythagoras], [no], [$RR$ or $CC$], [yes],
    [Orthogonal decomposition, @co3-thm-orthogonal-decomposition], [yes], [$RR$ or $CC$], [yes],
    [Adjoint, @co3-thm-adjoint-exists], [yes], [$RR$ or $CC$], [yes],
    [Matrix of the adjoint, @co3-prop-adjoint-matrix], [yes], [$RR$ or $CC$], [yes, and orthonormal bases],
    [Real spectral theorem, @co3-thm-spectral-real], [yes], [$RR$], [yes, and self-adjoint],
    [Complex spectral theorem, @co3-thm-spectral-complex], [yes], [$CC$], [yes, and normal],
    [Singular values, @co3-def-singular-values], [yes], [$RR$ or $CC$], [yes],
  )
]

Over $RR$, an operator on an *odd*-dimensional space still has a real eigenvalue. After complexifying, conjugation pairs the generalized eigenspaces for each nonreal $lambda$ and $overline(lambda)$, preserving their dimensions. By @co3-lem-primary-splitting, such pairs cannot account for odd dimension. For a real eigenvalue of the complexification, a nonzero real or imaginary part of a complex eigenvector is a real eigenvector. The adjoint needs finite dimension because its construction uses an orthonormal basis; over an infinite-dimensional Hilbert space an unbounded operator may have no adjoint with the same domain, as Part IV's Extended Note 4 (@ext3D) records.

== The Categorical Picture <co3-sec-op-categorical>

An operator is an endomorphism, and the right category packages the space and its operator together as a single object.

#definition([The category of operators $op("End")_K$])[
  For a field $K$, let $op("End")_K$ be the category whose objects are pairs $(V, T)$ where $V$ is a finite-dimensional $K$-vector space and $T : V -> V$ is linear, and whose morphisms $(V, T) -> (W, S)$ (*intertwiners*) are linear maps $f : V -> W$ commuting with the operators:
  $
    op("Hom")_(op("End")_K)((V, T), (W, S)) = {f in op("Hom")_K (V, W) : f compose T = S compose f},
  $
  with standard composition of linear maps and identity $id_V$.
] <co3-def-end-category>

Under this categorical lens, matrix similarity (@co3-def-similar) is simply isomorphism in $op("End")_K$, and diagonalizability is decomposition into one-dimensional biproducts.

#proposition([Isomorphisms of $op("End")_K$ are similarities])[
  Two objects $(V, T)$ and $(W, S)$ are isomorphic in $op("End")_K$ if and only if there is an isomorphism $f : V -> W$ with $S = f compose T compose f^(-1)$. In particular, for operators on $K^n$, isomorphism classes are similarity classes of matrices.
] <co3-prop-end-isomorphism>

#proof[
  An isomorphism in $op("End")_K$ is a linear isomorphism $f$ with $f compose T = S compose f$; composing on the right with $f^(-1)$ gives $S = f compose T compose f^(-1)$. Choosing bases turns this into @co3-def-similar. The statement is a definition unwinding, and its content is the identification: a matrix is not an object of $op("End")_K$ but a coordinate description of one.
]

Just as direct sums of vector spaces act as biproducts in $op("Vect")_K$, componentwise direct sums $(V plus.o W, T plus.o S)$ act as biproducts in $op("End")_K$, turning @co3-thm-diagonalisable-criterion into a structural decomposition statement.

#theorem("Diagonalizable objects are sums of one-dimensional ones")[
  Let $(V, T)$ be an object of $op("End")_K$ with $K$ arbitrary. Then $T$ is diagonalizable if and only if $(V, T) tilde.equiv plus.o_i (K, lambda_i)$ in $op("End")_K$, where $lambda_i in K$ and the sum is the biproduct of the category.
] <co3-thm-diagonalisable-sum>

#proof[
  A direct sum of one-dimensional objects $(K, lambda_i)$ (where $lambda_i$ denotes multiplication by $lambda_i$) is $(K^r, "diag"(lambda_1, dots, lambda_r))$, and an isomorphism from it to $(V, T)$ in $op("End")_K$ is a linear isomorphism carrying the standard basis of $K^r$ to a basis $v_1, dots, v_r$ of $V$ with $T (v_i) = lambda_i v_i$: that is, a basis of eigenvectors. This is @co3-def-basis and @co3-thm-diagonalisable-criterion read inside the category $op("End")_K$.
]

The categorical reading explains the role of the minimal polynomial. A finite-dimensional $K [x]$-module is an object of $op("End")_K$ by @co3-prop-polynomial-modules, and $op("End")_K$ is equivalent to the category of finite-dimensional $K [x]$-modules; diagonalizable objects are those that decompose as a sum of one-dimensional modules $K [x] slash (x - lambda_i)$, while the structure theorem in #note-ref(<ext3C>, [Part IV's Extended Note on module theory]) refines every object into cyclic blocks $K [x] slash (p_i^(n_i))$ with $p_i$ irreducible (producing Jordan normal form when $m_T$ splits).

Returning to the questions from the opening: changing basis conjugates the matrix of $T$, so intrinsic properties of an operator are isomorphism invariants in $op("End")_K$. When $m_T$ splits into linear factors (automatic over $CC$, failing for $90 degree$ rotation over $RR$), $T$ admits an upper-triangular basis and $V$ splits as a direct sum of generalized eigenspaces; when $m_T$ is also square-free, $T$ is diagonalizable; and on an inner product space, self-adjointness over $RR$ or normality over $CC$ aligns those eigenspaces orthogonally to produce an orthonormal eigenbasis---setting up the finite-group character and unitary decompositions of Chapter 6.

#key-idea[
  Matrices depend on chosen bases, so operator structure belongs to similarity classes in $op("End")_K$. Over any field $K$, the factorization of the minimal polynomial $m_T$ controls triangularizability ($m_T$ splits) and diagonalizability ($m_T$ splits with distinct roots) via B#("\u{00E9}")zout's identity in $K[x]$---with zero determinants. Adding an inner product introduces the adjoint $T^*$ and upgrades invariant eigenbases to *orthonormal* eigenbases exactly for self-adjoint operators over $RR$ and normal operators over $CC$.
]

#reference-note[
  Matrix representations, eigenvalues, invariant subspaces, upper-triangular form, inner product spaces, orthogonal decomposition, adjoints, and the real and complex spectral theorems follow Axler, *Linear Algebra Done Right* (4th ed.), #("\u{00A7}")#("\u{00A7}")3C, 5A--5D, 6A--6C, and 7A--7C. The determinant-free minimal-polynomial proofs of diagonalizability and generalized-eigenspace multiplicities, as well as the categorical identification with $op("End")_K$, are developed self-contained here; Jordan normal form appears in Part IV's Extended Note 3 (@ext3C).
]

== In Lean <co3-sec-operators-lean>

The `co3-operators` region of `lean/AlgebraAndRepresentation/ModulesAndVectorSpaces.lean` formalizes the eigenspace definition, diagonalization criterion, and real spectral theorem.

#block(breakable: false)[
  #lean-source("/lean/AlgebraAndRepresentation/ModulesAndVectorSpaces.lean", "co3-operators")
  #lean-snippet("/lean/AlgebraAndRepresentation/ModulesAndVectorSpaces.lean", "co3-operators")
]

`eigenspace_eq_ker` is @co3-def-eigenvalue with the kernel made explicit; its statement holds over any field and needs no finiteness, and it needs only the basic field and vector-space instances. `iSup_eigenspace_eq_top` is the diagonalization criterion of @co3-thm-diagonalisable-criterion in the form "the eigenspaces span"; note the two hypotheses in its type, `FiniteDimensional K V` and `IsAlgClosed K`, and note that it is stated for an operator satisfying a square-free polynomial equation rather than for a matrix. `exists_orthonormalBasis_eigenvectors` is @co3-thm-spectral-real, and its type records all three hypotheses: an `InnerProductSpace Real E`, self-adjointness `T.IsSymmetric`, and `FiniteDimensional Real E`. What the last declaration does *not* say is that the basis diagonalizes a matrix; the conclusion is about the operator, and the matrix statement follows only after a choice of basis.

== Exercises

#exercise("Matrices, composition and change of basis (foundational)")[
  Let $T : RR^2 -> RR^2$ have matrix $mat(2, 1; 0, 3)$ in the standard basis. (a) Compute $[T]_(B')$ for $B' = ((1,1), (1,0))$ from @co3-thm-change-of-basis, and check the result by computing $T$ on the two vectors of $B'$ directly. (b) Compute $[T^2]_(B')$ both as $[T]_(B')^2$ and from the definition, and explain which proposition makes them agree. (c) Explain in two sentences why the statement "the top-right entry of $[T]$ is $1$" is not a statement about $T$.
] <co3-exer-op-matrix>

#exercise("Eigenvalues without a determinant")[
  Let $T : CC^2 -> CC^2$ have matrix $mat(0, -1; 1, 0)$. (a) Find a nonzero polynomial of degree $2$ with $p (T) = 0$, and use the proof of @co3-thm-eigenvalue-exists to produce an eigenvector from it. (b) Do the same for $T$ with matrix $mat(1, 1; 0, 1)$, and explain why the minimal polynomial has degree $2$ rather than $1$. (c) Say precisely where the proofs use that the field is algebraically closed.
] <co3-exer-op-eigenvalue>

#exercise("Deciding diagonalizability")[
  For each matrix, decide whether it is diagonalizable over $RR$, over $CC$, or neither, and justify the answer with @co3-thm-diagonalisable-criterion and @co3-thm-minimal-polynomial-criterion: $mat(1, 2; 0, 3)$, $mat(0, -1; 1, 0)$, $mat(1, 1; 0, 1)$, $mat(2, 1; 1, 2)$. For the last one, exhibit an orthonormal basis of eigenvectors.
] <co3-exer-op-diagonalize>

#exercise("The spectral theorem in two dimensions \u{25C6}")[
  Let $T$ be a self-adjoint operator on a two-dimensional real inner product space with matrix $mat(a, b; b, c)$ in an orthonormal basis. (a) Show directly that the eigenvalues $(a + c plus.minus sqrt((a - c)^2 + 4 b^2)) slash 2$ are real and that eigenvectors for distinct eigenvalues are orthogonal, without quoting @co3-thm-spectral-real. (b) Show that the symmetry hypothesis $a_(1 2) = a_(2 1)$ (equal off-diagonal entries) is what fails for the matrix $mat(0, -1; 1, 0)$ of @co3-ex-rotation, and identify which step of the discriminant computation in (a) breaks. (c) Explain why the argument does not extend to a normal operator over $RR$.
] <co3-exer-op-spectral-two>

#exercise("Orthogonality and the equality case")[
  (a) Prove the parallelogram law

  $
    norm(u + v)^2 + norm(u - v)^2 = 2 norm(u)^2 + 2 norm(v)^2
  $

  from the axioms of @co3-def-inner-product, and deduce from @co3-thm-cauchy-schwarz that equality in $|lr(chevron.l  u, v  chevron.r)| <= norm(u) norm(v)$ holds if and only if $u, v$ are dependent. (b) Show that a linear map preserving the norm preserves the inner product, by expanding $norm(u + v)^2$ and $norm(u + i v)^2$ in the complex case. (c) Give an example of a norm-preserving linear map of $RR^2$ that is not self-adjoint.
] <co3-exer-op-orthogonality>

#exercise("Reading the Lean declarations and the ledger \u{25C6}")[
  (a) Explain, using @co3-sec-ledger, why `iSup_eigenspace_eq_top` carries the instance `[IsAlgClosed K]` while `eigenspace_eq_ker` needs no algebraic-closure or finite-dimension instance. (b) State exactly what `exists_orthonormalBasis_eigenvectors` asserts and what it does not: in particular, why it says nothing about a matrix. (c) The type of `iSup_eigenspace_eq_top` assumes a square-free polynomial $p$ with $p (T) = 0$ rather than assuming that the minimal polynomial is square-free; explain why the two hypotheses are equivalent for the operators of this chapter.
] <co3-exer-op-lean>

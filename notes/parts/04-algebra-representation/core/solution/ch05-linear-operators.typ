#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 5 --- Linear Operators and Structure])

#solution(<co3-exer-op-spectral-two>)[
  *(a) Step 1: self-adjointness forces symmetry.* In an orthonormal basis $(e_1, e_2)$ the entries of the matrix of $T$ are $a_(i j) = lr(chevron.l  T e_j, e_i  chevron.r)$. Self-adjointness gives
  $
    a_(i j) &= lr(chevron.l  T e_j, e_i  chevron.r) \
      &= lr(chevron.l  e_j, T e_i  chevron.r) \
      &= overline(a_(j i)),
  $
  and over $RR$ this is $a_(i j) = a_(j i)$. So the matrix is $mat(a, b; b, c)$ with $a, b, c in RR$.

  *Step 2: the characteristic polynomial.* For this symmetric matrix,
  $
    chi (lambda) &= det (lambda I - A) \
      &= lambda^2 - (a + c) lambda + (a c - b^2),
  $
  whose discriminant is
  $
    (a + c)^2 - 4 (a c - b^2) &= (a - c)^2 + 4 b^2 \
      &>= 0.
  $
  A sum of squares is non-negative, so the eigenvalues
  $
    lambda_(plus.minus) \
      &= (a + c plus.minus sqrt((a - c)^2 + 4 b^2)) slash 2
  $
  are real.

  *Step 2b: the case of a repeated eigenvalue.* The eigenvalues coincide exactly when $(a - c)^2 + 4 b^2 = 0$, that is, $a = c$ and $b = 0$, in which case $A = a I$ and every orthonormal basis is an eigenbasis. When $(a - c)^2 + 4 b^2 > 0$, the two eigenvalues are distinct and Step 3 forces orthogonality.

  *Step 3: orthogonality.* Suppose $T u = lambda u$ and $T v = mu v$ with $lambda != mu$. Then
  $
    lambda lr(chevron.l  u, v  chevron.r) &= lr(chevron.l  T u, v  chevron.r) \
      &= lr(chevron.l  u, T v  chevron.r) \
      &= mu lr(chevron.l  u, v  chevron.r),
  $
  using self-adjointness in the middle step and the reality of the eigenvalues at the two ends. Hence $(lambda - mu) lr(chevron.l  u, v  chevron.r) = 0$ and $lr(chevron.l  u, v  chevron.r) = 0$. This is @co3-prop-selfadjoint-eigenvalues in dimension $2$, and no coordinate computation is needed for it: orthogonality is structural.

  Normalizing one eigenvector for each distinct eigenvalue yields an orthonormal eigenbasis of the two-dimensional space, establishing @co3-thm-spectral-real in dimension $2$ directly.

  *(b) Where the rotation escapes.* Let $A = mat(0, -1; 1, 0)$ be the rotation of @co3-ex-rotation. Its off-diagonal entries are $-1$ and $+1$, so $A != A^T$ and $A$ is not self-adjoint: the hypothesis used in Step 1, which allows one symbol $b$ for both off-diagonal entries, fails.

  In the computation, the step that breaks is the passage from a general $2 times 2$ matrix $mat(a, b; c, d)$ to a symmetric one. The general characteristic polynomial is $lambda^2 - (a + d) lambda + (a d - b c)$, with discriminant
  $
    (a - d)^2 + 4 b c,
  $
  and for a symmetric matrix $b c = b^2 >= 0$, whereas for the rotation $b c = (-1)(1) = -1 < 0$, so the discriminant is $-4$ and the eigenvalues are $plus.minus i$. The formula with $(a - c)^2 + 4 b^2$ is not merely an unlucky choice of notation: it is valid only under the symmetry hypothesis, and the rotation shows what its failure produces.

  *(c) Why normality is not enough over $RR$.* Among real $2 times 2$ normal matrices, the non-symmetric ones are precisely rotation-scalings, whose discriminant is negative. Let $A = mat(a, b; c, d)$ be real and normal, that is $A^T A = A A^T$. Comparing the two products entry by entry gives $a^2 + c^2 = a^2 + b^2$, hence $c^2 = b^2$, and $a b + c d = a c + b d$, that is $(a - d)(b - c) = 0$. So either $b = c$, and $A$ is symmetric, or $a = d$ together with $c = plus.minus b$.

  In the second case, if $c = b$ we are symmetric again; if $c = -b$ then
  $
    A &= mat(a, b; -b, a), \
    chi (lambda) &= (lambda - a)^2 + b^2,
  $
  which has no real root when $b != 0$. Thus a real normal matrix is either self-adjoint or a rotation-scaling, and the rotation-scaling has discriminant $-4 b^2 < 0$. The step of part (a) that cannot be repeated is the use of symmetry to make $b c = b^2 >= 0$; normality permits $b c < 0$, and that sign change is exactly what produces the non-real eigenvalues. Over $CC$ the same operator does have eigenvalues $a plus.minus i b$ with orthogonal eigenvectors, which is @co3-thm-spectral-complex recovering what the real theorem cannot say.

  *Where the argument is repaired.* The real spectral theorem avoids this case by assuming self-adjointness rather than normality, and the computation above shows why the stronger hypothesis is not an artifact of the proof: symmetry is what makes the discriminant non-negative. A normal operator over $RR$ that is not self-adjoint is a rotation-scaling $a I + b J$ (with $b != 0$); it preserves the inner product only when $a^2 + b^2 = 1$, and otherwise scales lengths by $sqrt(a^2 + b^2)$ while rotating by a fixed angle, so it has no real eigenvector.
]

#solution(<co3-exer-op-lean>)[
  *(a) Why one declaration has instances and the other does not.* The declaration
  `eigenspace_eq_ker (f : Module.End K V) (mu : K) : f.eigenspace mu = LinearMap.ker (f - mu \u{2022} 1)`
  restates the definition: the eigenspace for $mu$ is the kernel of $f - mu$ times the identity. No eigenvalue has to exist, no dimension is used, and no hypothesis on $K$ beyond being a field appears, so the declaration needs only the basic field and vector-space instances.

  The declaration `iSup_eigenspace_eq_top` is a theorem, not a restatement: it concludes that the eigenspaces, indexed by all $mu in K$, span $V$. It assumes a square-free polynomial $p$ with $p (f) = 0$; over an algebraically closed field $p$ splits into distinct linear factors.

  The instance `[IsAlgClosed K]` guarantees that $p$ splits over the indexing field $K$. Over $RR$ the rotation of @co3-ex-rotation satisfies $p (T) = 0$ for the square-free $p = x^2 + 1$, yet every real eigenspace is zero and the supremum is the bottom element, not the top. The Lean declaration includes `[FiniteDimensional K V]`. The polynomial argument for spanning in @co3-thm-minimal-polynomial-criterion, however, works in any dimension once a split square-free annihilator is given: the finite B#("\u{00E9}")zout identity still expresses every vector as a sum of eigenvectors.

  *(b) What the spectral declaration asserts, and does not.* The declaration
  `exists_orthonormalBasis_eigenvectors (T : E ->\u{2097}[Real] E) (hT : T.IsSymmetric) : exists  (b : OrthonormalBasis (Fin (Module.finrank Real E)) Real E) (mu : Fin (Module.finrank Real E) -> Real), forall  i, Module.End.HasEigenvector T (mu i) (b i)`
  says: for a self-adjoint real operator on a finite-dimensional real inner product space, there exist an orthonormal basis $b$ indexed by $op("Fin") (dim E)$ and a real-valued function $mu$ on the index set such that every basis vector is an eigenvector of $T$ with eigenvalue $mu (i)$.

  What it does not assert is any statement about matrices. It does not mention $RR^n$, does not produce a change-of-basis matrix, does not say that a given matrix is diagonal, and does not even say that the $mu (i)$ are distinct. To obtain a matrix statement one must first choose an orthonormal basis and use it to identify $E$ with $RR^n$; the matrix form is a corollary, while the theorem is deliberately about the operator. This separation is the formal counterpart of the warning in @co3-sec-matrices that a matrix is data attached to a choice of bases.

  *(c) Why the two hypotheses are equivalent.* Let $V$ be finite-dimensional and $T : V -> V$ linear. If the minimal polynomial $m_T$ is square-free, take $p = m_T$: then $p$ is square-free and $p (T) = 0$, so the Lean hypothesis holds.

  Conversely, suppose $p$ is square-free with $p (T) = 0$. The minimal polynomial divides every polynomial annihilating $T$ (@co3-def-minimal-polynomial), so $m_T$ divides $p$. No square of an irreducible polynomial divides $p$, hence none divides $m_T$, and $m_T$ is square-free. Under the algebraic-closure hypothesis it also splits, so $T$ is diagonalizable by @co3-thm-minimal-polynomial-criterion.

  The formal declaration states the $p$-form rather than the $m_T$-form so that mathlib's semisimplicity criterion applies to any square-free annihilating polynomial without first constructing $m_T$. Finite dimension guarantees that a nonzero annihilating polynomial exists. If one is already given, the principal-ideal argument gives $m_T$ in any dimension, and the equivalence above needs no finite-dimensionality assumption. In infinite dimension a nonzero annihilator need not exist at all, as the differentiation operator of @ext3D shows.
]

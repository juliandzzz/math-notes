#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 4 --- Homology and Cohomology])

#solution(<co4-u2-exer-boundary-triangle>)[
  *(a) The chain groups.* The proper faces of a $2$-simplex give:
  $
    C_0 (K) &= ZZ v_0 plus.o ZZ v_1 plus.o ZZ v_2 \
    C_1 (K) &= ZZ e_(01) plus.o ZZ e_(02) plus.o ZZ e_(12) \
    C_2 (K) &= 0.
  $
  Since $partial_1 [v_i v_j] = v_j - v_i$ and $partial_0 = 0$, the matrix of
  $partial_1$ in the bases $(e_(01), e_(02), e_(12))$ and $(v_0, v_1, v_2)$ is
  $ partial_1 = mat(-1, -1, 0; 1, 0, -1; 0, 1, 1) . $

  *(b) Cycles.* For $a e_(01) + b e_(02) + c e_(12)$ the boundary is
  $-(a + b) v_0 + (a - c) v_1 + (b + c) v_2$, which vanishes exactly when $a = c = -b$.
  Hence $Z_1 (K) = ZZ (e_(01) - e_(02) + e_(12)) tilde.equiv ZZ$. That cycle is the oriented boundary
  of the missing $2$-simplex: with
  $partial_2 [v_0 v_1 v_2] = [v_1 v_2] - [v_0 v_2] + [v_0 v_1]$ it is the three edges of the
  triangle, each traversed once in the boundary direction.

  *(c) Homology.* Since $C_2 (K) = 0$ we have $B_1 (K) = 0$, so $H_1 (K) = Z_1 (K) tilde.equiv ZZ$.
  The first two columns generate all coefficient vectors summing to zero:
  $(-a-b, a, b) = a (-1,1,0) + b (-1,0,1)$. Thus $im partial_1$ is the kernel
  of the coefficient-sum map $C_0 (K) -> ZZ$, so $H_0 (K) = C_0 (K) \/ im partial_1 tilde.equiv ZZ$.
  The complex $K$ is the boundary of a triangle,
  hence a circle, and the answer agrees with @co4-u2-thm-circle: $H_0 tilde.equiv ZZ$, $H_1 tilde.equiv ZZ$,
  higher groups zero.
]

#solution(<co4-u2-exer-retract>)[
  *(a) Direct summand.* From $r compose i = "id"_A$ and functoriality,
  $H_n (r) compose H_n (i) = "id"_(H_n (A))$, so $H_n (i)$ is injective and $H_n (r)$ is
  surjective. Define $ phi : H_n (A) plus.o ker H_n (r) -> H_n (X) , quad phi (a, k) = H_n (i)(a) + k . $
  It is injective: applying $H_n (r)$ to $H_n (i)(a) + k = 0$ gives $a = 0$, hence $k = 0$.
  It is surjective: for $x in H_n (X)$ the element $x - H_n (i) H_n (r)(x)$ lies in
  $ker H_n (r)$, since:
  $
    H_n (r) (x - H_n (i) H_n (r)(x)) &= H_n (r)(x) - H_n (r)(x)\
    &= 0,
  $
  so
  $ x = phi (H_n (r)(x), x - H_n (i) H_n (r)(x)). $
  Hence $H_n (X) tilde.equiv H_n (A) plus.o ker H_n (r)$.

  *(b) Homotopy equivalences.* Let $g$ be a homotopy inverse of $f$. By homotopy invariance
  and functoriality, $H_n (g) compose H_n (f) = H_n (g compose f) = "id"$ and
  $H_n (f) compose H_n (g) = H_n (f compose g) = "id"$, so $H_n (f)$ is an isomorphism with
  inverse $H_n (g)$.

  *(c) Disks and Euclidean spaces.* The disk $D^k$ and $RR^k$ are contractible, so
  @co4-u2-cor-contractible gives $H_0 tilde.equiv ZZ$ and $H_n = 0$ for $n > 0$.

  *(d) No retraction.* If $r : D^2 -> S^1$ were a retraction, part (a) would make
  $H_1 (S^1) tilde.equiv ZZ$ a direct summand of $H_1 (D^2) = 0$, which is impossible.
]

#solution(<co4-u2-exer-spheres>)[
  *(a) The cover.* Stereographic projection identifies $S^n$ minus a point with $RR^n$, so
  $A$ and $B$ are open and contractible. The intersection $A inter B = S^n without {N, S}$ deformation
  retracts onto the equator $S^(n-1)$, so it has the homology of $S^(n-1)$.

  *(b) Induction.* Apply @co4-u2-thm-mayer-vietoris to $A, B$. For $k >= 2$ the groups
  $H_k (A)$, $H_k (B)$, $H_(k-1) (A)$ and $H_(k-1) (B)$ all vanish, so the sequence gives
  $H_k (S^n) tilde.equiv H_(k-1) (A inter B) tilde.equiv H_(k-1) (S^(n-1))$. For $k = 1$ and $n >= 2$ the
  intersection is path-connected, so $Phi : H_0 (A inter B) -> H_0 (A) plus.o H_0 (B)$ is the
  injective map $x |-> (x, -x)$; exactness gives $H_1 (S^n) = 0$ and
  $H_0 (S^n) tilde.equiv (ZZ plus.o ZZ) \/ ZZ tilde.equiv ZZ$. The case $n = 1$ starts the induction: then $A inter B$
  is homotopy equivalent to $S^0$, $H_0 (A inter B) tilde.equiv ZZ^2$, and
  $Phi (x, y) = (x + y, -(x + y))$, whose kernel is $ZZ$; hence $H_1 (S^1) tilde.equiv ZZ$ and
  $H_0 (S^1) tilde.equiv ZZ$, as in @co4-u2-thm-circle. Induction on $n$ now gives $H_0 (S^n) tilde.equiv ZZ$,
  $H_n (S^n) tilde.equiv ZZ$ and $H_k (S^n) = 0$ for $0 < k < n$.

  *(c) Reduced groups.* Since $S^n$ is path-connected, $tilde(H)_0 (S^n) = 0$, and
  $tilde(H)_n (S^n) tilde.equiv ZZ$ with all other reduced groups zero; for $n = 1$ this says that
  the circle has exactly one non-vanishing reduced group, in degree $1$.
]

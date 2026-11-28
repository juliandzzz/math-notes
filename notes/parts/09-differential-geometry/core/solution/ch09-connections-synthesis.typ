#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 9 --- Connecting the Structures])

#solution(<co4-u6-exer-functor-iso>)[
  Let $g = f^(-1)$ be the inverse of $f$. Then $g compose f = "id"_X$ and
  $f compose g = "id"_Y$, so functoriality gives
  $
    F(g) compose F(f) &= F(g compose f) \
                       &= F("id"_X) \
                       &= "id"_(F X),
  $
  and likewise
  $F(f) compose F(g) = "id"_(F Y)$. Hence $F(f)$ is an isomorphism with inverse
  $F(g)$.

  For spaces, a homeomorphism $f : X -> Y$ is an isomorphism in $op("Top")$, so
  $H_n (f) : H_n (X) -> H_n (Y)$ is an isomorphism for every $n$: the inverse is
  $H_n (f^(-1))$, and no hypothesis on the spaces is needed. For the fundamental
  group, a homeomorphism need not preserve a chosen basepoint, so the correct
  statement is: $f$ induces an isomorphism
  $pi_1 (f) : pi_1 (X, x_0) -> pi_1 (Y, f(x_0))$, and for any basepoint $y_0$ in
  the path component of $f(x_0)$ (in particular, any $y_0 in Y$ when $Y$ is
  path-connected), composing with the conjugation isomorphism
  $pi_1 (Y, f(x_0)) tilde.equiv pi_1 (Y, y_0)$ along a path gives an isomorphism
  $pi_1 (X, x_0) tilde.equiv pi_1 (Y, y_0)$ of abstract groups.

  For representations, an isomorphism $phi : G -> H$ is an isomorphism in the
  category of groups, and the restriction functor of @co4-u6-prop-restriction
  gives $op("Res")_phi : op("Rep")_k (H) -> op("Rep")_k (G)$ with inverse
  $op("Res")_(phi^(-1))$, since $op("Res")_(phi compose phi^(-1)) =
  op("Res")_"id"$. The equivalence is between categories, not merely a bijection
  of objects: intertwiners are preserved on the nose.
]

#solution(<co4-u6-exer-line-circle>)[
  A left-invariant vector field on an abelian Lie group is determined by its value
  at the identity, and the Lie bracket of two such fields is the bracket of the
  corresponding constant-coefficient fields in a translation-invariant
  trivialization. Both $op("Lie")(RR)$ and $op("Lie")(S^1)$ are therefore
  one-dimensional with zero bracket, hence isomorphic: choose any nonzero tangent
  vector at the identity on each side. An isomorphism is not canonical, because a
  one-dimensional real vector space has no preferred nonzero element, but it
  exists.

  The groups are not isomorphic. $S^1$ is compact and $RR$ is not, and a
  Lie-group isomorphism is in particular a homeomorphism. Equivalently,
  $pi_1 (S^1) tilde.equiv ZZ$ while $pi_1 (RR) = 1$, so the fundamental group, which is a
  functor on based spaces, separates them.

  The integration theorem asserts a bijection
  $op("Hom")(G,H) tilde.equiv op("Hom")(op("Lie")(G), op("Lie")(H))$ when $G$ is connected
  and *simply connected*. Take $G = S^1$ and $H = RR$: the hypothesis fails,
  and indeed $op("Hom")(S^1, RR)$ is trivial, because a continuous homomorphism
  from a compact group to $RR$ has compact image, hence image ${0}$, whereas
  $op("Hom")(op("Lie")(S^1), op("Lie")(RR)) tilde.equiv RR$ is nontrivial. In the other
  direction, with $G = RR$ (simply connected) and $H = S^1$, identify
  $op("Lie")(S^1)$ with $RR$ by sending $1$ to $2 pi i$. The identity map of these
  Lie algebras integrates to $t |-> e^(2 pi i t)$, the universal covering $RR -> S^1$,
  not an isomorphism.
]

#solution(<co4-u6-exer-descent>)[
  Write $pi : op("SU")(2) -> op("SO")(3)$ for the double cover, with kernel
  ${I, -I}$. If a representation $rho$ of $op("SU")(2)$ satisfies
  $rho = tilde(rho) compose pi$, then
  $
    rho (-I) &= tilde(rho) (pi (-I)) \
             &= tilde(rho) (I) \
             &= "id",
  $
  So the obstruction is
  the value of $rho$ at the central element $-I$.

  For the standard two-dimensional representation $V_1 = CC^2$, the group
  $op("SU")(2)$ acts by matrix multiplication, and $-I$ acts as the scalar $-1$,
  not as the identity. Hence $V_1$ does not descend: lifting a $2 pi$-rotation
  loop in $op("SO")(3)$ to a path in $op("SU")(2)$ from $I$ to $-I$ shows that
  a single-valued representation of $op("SO")(3)$ would have to return to the
  identity rather than $-1$ on $CC^2$.

  For the real adjoint representation of $op("SU")(2)$ on $op("Lie")(op("SU")(2)) = op(frak(s) frak(u))(2) tilde.equiv RR^3$, the
  element $-I$ acts by conjugation on the Lie algebra, and conjugation by the
  central element $-I$ is the identity on $op(frak(s) frak(u))(2)$ (the center acts
  trivially in the adjoint representation). Hence $-I$ acts as $+1$, and this real
  adjoint representation descends to the defining three-dimensional real
  representation of $op("SO")(3)$ on $RR^3$ (since conjugation by a unit quaternion
  is a rotation and every rotation arises this way). Extending scalars to $CC$
  identifies the complexified adjoint representation with the complex
  three-dimensional irreducible representation $V_2 tilde.equiv op(frak(s) frak(u))(2) times.o_RR CC$ (real dimension $6$), on which $-I$ likewise acts as $(-1)^2 = +1$, so $V_2$ descends to the complexification $RR^3 times.o_RR CC tilde.equiv CC^3$ of the defining representation of $op("SO")(3)$. In general, the complex irreducible $V_n$ descends exactly when $n$ is even.
]
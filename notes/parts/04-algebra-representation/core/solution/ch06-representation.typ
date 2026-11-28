// Solutions to selected exercises of Chapter 06.

#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 6 --- Representation Theory])

#solution(<co4-u5-exer-module-dictionary>)[
  (a) The group law $sigma^2 = e$ determines the multiplication in $k[G]$: $e$ is the unit,
  $sigma$ is invertible, and
  $
    (a e + b sigma)(c e + d sigma) &= a c e + a d sigma + b c sigma + b d e \
      &= (a c + b d) e + (a d + b c) sigma.
  $
  The corresponding module structure on $V = k^2$ is
  $
    (a e + b sigma) dot (x, y) &= a (x, y) + b (y, x) \
      &= (a x + b y, b x + a y),
  $
  which one checks is associative and unital by expanding both $(r s) dot v$ and
  $r dot (s dot v)$ in the basis $(e, sigma)$.

  (b) The one-object category $bold(B) G$ has one object $ast$ and one morphism $g : ast -> ast$
  for each $g in G$, with composition the group product. A functor
  $F : bold(B) G -> op("Vect")_k$ is the data of a vector space $F(ast) = V$, a linear map
  $F(g) : V -> V$ for every $g$, and the functor laws $F(op("id")_ast) = op("id")_V$ and
  $F(g h) = F(g) F(h)$; these are exactly the axioms for a homomorphism $G -> op("GL")(V)$.
  Here $F(e) = op("id")_V$ and $F(sigma)$ is the swap $(x, y) |-> (y, x)$, whose square is the
  identity, so the functor laws hold. Conversely every representation produces such a functor,
  and the two constructions are mutually inverse, so the two descriptions agree on the nose
  rather than only up to isomorphism.

  (c) Let $op("char") k != 2$. The swap fixes $(1, 1)$ and acts on $(1, -1)$ as $-1$, so
  $k(1, 1)$ and $k(1, -1)$ are subrepresentations. They are lines, hence irreducible, and they
  span $V$ because $2$ is invertible; therefore $V tilde.equiv k(1, 1) plus.o k(1, -1)$ is a direct sum of two
  irreducibles. A one-dimensional subrepresentation is an eigenline of the swap, and the swap
  has exactly the two eigenspaces just displayed, so these are all the proper nonzero
  subrepresentations.

  (d) Let $op("char") k = 2$. Then $t^2 - 1 = (t - 1)^2$ in $k[t]$, so $(t - 1)$ is the unique
  maximal ideal of $k[G] = k[t] \/ ((t - 1)^2)$, and $sigma - e$ is a nonzero nilpotent element. The
  swap is unipotent: $(sigma - e)(x, y) = (x + y)(1, 1)$, so its kernel is the diagonal
  $k(1, 1)$, which is nonzero and is the only eigenline. Hence $k(1, 1) subset.eq V$ has no invariant
  complement: a one-dimensional complement would be another eigenline, and the eigenspace of
  the swap is one-dimensional. Thus $V$ is reducible but not decomposable, and Maschke's
  conclusion fails here because $op("char") k = 2 = |G|$ divides the group order.
]

#solution(<co4-u5-exer-schur-real>)[
  (a) A one-dimensional subrepresentation of $V = RR^2$ would be an eigenline of
  $J = mat(0, -1; 1, 0)$. Its characteristic polynomial is $t^2 + 1$, which has no real root,
  so $J$ has no real eigenvector and $V$ has no invariant line; since a proper subspace of $RR^2$ is
  either zero or a line, $V$ is irreducible over $RR$.

  (b) Let $A = mat(a, b; c, d)$ commute with $J$. Comparing the two products
  $
    A J &= mat(b, -a; d, -c), quad "and" \
    J A &= mat(-c, -d; a, b).
  $
  gives $c = -b$ and $d = a$, so $A = a I + t J$ for some $a, t in RR$. The map
  $a I + t J |-> a + t i$ is an isomorphism of $RR$-algebras
  $op("End")_(RR[G])(V) tilde.equiv CC$: it is bijective onto $CC$ and multiplicative because
  $J^2 = -I$. In particular $op("End")_(RR[G])(V)$ is two-dimensional over $RR$ and is not
  $RR$ itself.

  (c) Complexifying, $CC times.o_RR V tilde.equiv CC^2$ and $sigma$ acts by the same matrix $J$. Over $CC$ the
  vector $(1, -i)$ satisfies $J(1, -i) = (i, 1) = i (1, -i)$, so it is an eigenvector for the
  character $chi_1$ with $chi_1(sigma) = i$, while $(1, i)$ is an eigenvector for
  $chi_3(sigma) = i^3 = -i$. Therefore $CC times.o_RR V tilde.equiv chi_1 plus.o chi_3$.

  (d) The hypothesis that fails in @co4-u5-cor-schur-scalar is that $k$ be algebraically
  closed: $RR$ is not, and $op("End")_(RR[G])(V) = CC$ has dimension $2$ over $RR$, so
  endomorphisms need not be scalars; $J$ itself is not a real scalar. What survives over an
  arbitrary field is the first half of Schur's lemma: the kernel and the image of an
  intertwiner between irreducibles are subrepresentations, so an intertwiner is zero or
  bijective. It is the description of $op("End")_G (V)$ as $k$ that needs algebraic closure;
  in general $op("End")_G (V)$ is a division algebra containing $k$, here $CC$.
]

#solution(<co4-u5-exer-maschke-charp>)[
  (a) Write $rho(sigma) = I + N$ with $N = mat(0, 1; 0, 0)$ and $N^2 = 0$. In $k = FF_p$ the
  binomial coefficients $binom(p, j)$ vanish for $1 <= j <= p - 1$, so
  $(I + N)^p = I + N^p = I$. Since $sigma$ has order $p$, this shows that $rho$ respects the
  relation $sigma^p = e$ and hence defines a homomorphism $G -> op("GL")_2 (k)$.

  (b) The line $k e_1$ is invariant because $rho(sigma) e_1 = e_1$. If $k v$ with $v != 0$ were
  an invariant complement, then $rho(sigma) v = lambda v$ for some $lambda in k^times$ and
  $v = (v_1, v_2)$ with $v_2 != 0$. But
  $rho(sigma)(v_1, v_2) = (v_1 + v_2, v_2)$, and comparing the second coordinate gives
  $lambda = 1$, so the first coordinate forces $v_2 = 0$, a contradiction. Hence $k e_1$ has no
  invariant complement and $V$ is reducible but not semisimple.

  (c) The group algebra is $k[G] = k[t] \/ (t^p - 1)$, and in characteristic $p$ one has
  $t^p - 1 = (t - 1)^p$. Thus $k[G] tilde.equiv k[t] \/ ((t - 1)^p)$, and $(t - 1)$ is the unique
  maximal ideal of $k[t] \/ ((t - 1)^p)$ (every element outside $(t - 1)$ has nonzero constant
  term modulo $t - 1$ and is invertible via the finite geometric inverse of the nilpotent
  part). The maximal ideal $I = (t - 1)$ is nilpotent and nonzero, generated by $sigma - e$. For any
  simple module $S$, the submodule $I S$ must be $0$ or $S$. If $I S = S$, then $I^p S = S$,
  contradicting $I^p = 0$. So $I$ annihilates every simple module. It does not annihilate the
  regular module, since $(sigma - e) dot 1 != 0$; so the regular module cannot be a
  direct sum of simple modules. Thus $k[G]$ is not semisimple.

  (d) Let $W$ be a finite-dimensional irreducible representation and set $N = rho(sigma) - I$.
  Since $rho(sigma)^p = I$ and $k$ has characteristic $p$, the binomial theorem gives $N^p = 0$.
  Thus $op("ker") N$ is nonzero; it is invariant because $N$ commutes with $rho(sigma)$. Irreducibility
  forces $op("ker") N = W$, so $N = 0$ and $rho(sigma) = I$. Hence the only irreducible representation of $G$ over $k$ is
  the trivial one-dimensional one, whereas $G$ is abelian and has $p$ conjugacy classes. So
  there are fewer irreducibles than conjugacy classes: the bijection predicted by character
  theory needs $op("char") k divides.not |G|$, and the two-dimensional module of (b) has two trivial
  composition factors, so its character is the character of $k plus.o k$ although it is not
  isomorphic to $k plus.o k$.
]

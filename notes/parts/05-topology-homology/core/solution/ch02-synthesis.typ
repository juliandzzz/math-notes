#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 2 --- Structural Synthesis])

#solution(<co3-exer-syn-products>)[
  *(a) The metric of a product is forced.* Let $d$ be a metric on $X times Y$ for which both
  projections are short. Shortness of $pi_1$ says $d_X (pi_1 p, pi_1 q) <= d (p, q)$ for all
  $p, q$, and shortness of $pi_2$ says $d_Y (pi_2 p, pi_2 q) <= d (p, q)$; hence
  $max(d_X, d_Y) <= d$. For the reverse inequality apply the universal property to the two
  projections themselves, taken as short maps out of $(X times Y, max(d_X, d_Y))$: the induced
  map is the identity of $X times Y$, which is therefore short from $max(d_X, d_Y)$ to $d$, so
  $d <= max(d_X, d_Y)$. Hence $d = max(d_X, d_Y)$, and the universal property of
  @co3-prop-syn-products follows because
  $max(d_X (f z, f z'), d_Y (g z, g z')) <= d_Z (z, z')$ for short $f, g$.

  *(b) The sum metric on $RR times RR$.* Write $d_1 ((x, y), (x', y')) = abs(x - x') + abs(y -
  y')$. Then $d_1 >= max >= d_X, d_Y$, so both projections are short for $d_1$: the first
  condition of (a) does not force the metric. It is the pairing condition that fails. Take
  $Z = (RR, abs(dot))$ and $f = g = "id"$, both short; the pairing $z |-> (z, z)$ would have to be
  short, but for $z != z'$ the distances satisfy:
  $
    d_1 ((z, z), (z', z')) &= 2 abs(z - z')\
    &> abs(z - z')\
    &= d_Z (z, z').
  $

  So $(RR^2, d_1)$ is not a product in $op("Met")$, although it is one in $op("Top")$ by (c).

  *(c) One topology, three metrics.* On $RR^n$ the inequalities
  $max_i abs(x_i - y_i) <= (sum_i abs(x_i - y_i)^2)^(1 slash 2) <= sum_i abs(x_i - y_i) <= n
  max_i abs(x_i - y_i)$ show that the three metrics are Lipschitz equivalent, hence induce the
  same topology (both identity maps are homeomorphisms, @co3-def-topology). The balls of $max$ are
  products of open intervals, so its topology is the product topology; being the same topology, it
  is the product topology for all three, and the projections are continuous for it
  (@co3-def-product, #part-ref(<co3-thm-product-characteristic>, [the product characteristic theorem])). Thus all three compute the product in $op("Top")$, and only $max$
  computes it in $op("Met")$ with the usual projections.

  *(d) The coproduct in $op("Met")_1$.* Let $X union.sq Y$ carry the metric equal to $d_X$ on $X$, to
  $d_Y$ on $Y$, and $d (x, y) = 1$ across summands. It is a metric: positivity, symmetry and the
  identity of indiscernibles are clear, and for the triangle inequality the only case not
  inherited is $x, x' in X$, $y in Y$, where $d_X (x, x') <= 1 <= 1 + 1$. All distances are at most $1$, so
  it lies in $op("Met")_1$. Given short $f : X -> Z$, $g : Y -> Z$ with $"diam" Z <= 1$, the map
  $k$ defined by cases is short: on a summand it is $f$ or $g$, and across summands
  $d_Z (f x, g y) <= 1 = d (x, y)$. It is the only such map because it is determined on the
  underlying set. The distance $1$ is forced as well: for $Z = {0, 1}$ with $d_Z (0, 1) = 1$ the
  constant maps $f = 0$, $g = 1$ are short, so $1 = d_Z (f x, g y) <= d (x, y) <= 1$. In
  $op("Met")$ the same argument with $Z = RR$ and $g_c$ the constant map $c$, $f (x) = abs(x)$,
  forces $d (i x, j y) >= abs(abs(x) - c)$ for every $c$, hence infinite distance, which no metric
  allows: there is no coproduct of $RR$ with itself in $op("Met")$.
]

#solution(<co3-exer-syn-z-in-q>)[
  *(a) The group $QQ slash ZZ$.* It is the quotient of the abelian group $(QQ, +)$ by the subgroup
  $ZZ$, hence an abelian group. If $r = m slash n$ with $n >= 1$ then
  $n (r + ZZ) = m + ZZ = 0$, so every element has finite order. The elements of order dividing $n$
  are those with $n r in ZZ$, that is $r in (1 slash n) ZZ$, and the map
  $k + n ZZ |-> k slash n + ZZ$ is an isomorphism $ZZ slash n ZZ -> (1 slash n) ZZ slash ZZ$: it is
  well defined because $k slash n - k' slash n = (k - k') slash n in ZZ$ when $k - k' in n ZZ$,
  injective by the same computation, and surjective by construction. So the elements of order
  dividing $n$ form a cyclic subgroup of order $n$, and $QQ slash ZZ$ is the union of these over
  $n$ (every element has finite order). In particular it is a torsion group and, as a set, countable
  union of finite sets.

  *(b) $ZZ$ is a subring of $QQ$ and not an ideal.* It contains $1$ and is closed under addition,
  subtraction and multiplication, so the inclusion is a unital homomorphism and a monomorphism of
  rings: $ZZ$ is a subobject of $QQ$ in $op("Ring")$ (@co3-prop-syn-mono). It is not an ideal:
  $2 in ZZ$ and $1 slash 3 in QQ$ but $2 dot (1 slash 3) = 2 slash 3 in.not ZZ$ (#part-ref(<co3-def-ideal>, [the definition of an ideal])).
  The subgroup $ZZ$ therefore gives a quotient in the category of abelian groups,
  $QQ slash ZZ$, and no quotient ring: a ring quotient by $ZZ$ would have to be $QQ slash I$ for
  an ideal $I$ containing $ZZ$, and the ideal generated by $ZZ$ is $QQ$ itself, since $QQ$ is a
  field and $ZZ != {0}$; then $QQ slash I = 0$, not $QQ slash ZZ$.

  *(c) No unital ring quotient with the given quotient map.* Suppose $QQ slash ZZ$ carried
  a ring structure and the quotient map $pi : QQ ->> QQ slash ZZ$ were a unital homomorphism. Then
  $pi (1) = 1$ and $pi (1) = 0$ because $1 in ZZ$ lies in the kernel of the quotient map of
  groups, so $1 = 0$: the ring would be the zero ring. But $pi$ is surjective onto a group with
  more than one element ($1 slash 2 + ZZ != ZZ$), and the zero ring has one element. Contradiction.
  The general rule is the one of @co3-sec-syn-subobjects: quotienting a ring by an additive subgroup
  requires the subgroup to be a two-sided ideal. Being a unital subring, as $ZZ subset.eq QQ$ is, does not suffice.
]

#solution(<co3-exer-syn-free-module>)[
  *(a) The universal property.* Let $F S$ be the set of finitely supported families
  $(r_s)_(s in S)$ with the componentwise abelian group structure and scalar multiplication, and
  let $eta_S (s) = e_s$ be the family that is $1$ at $s$ and $0$ elsewhere. Given a map
  $phi : S -> U M$, define:
  $
    overline(phi) (sum_(s in S) r_s e_s) = sum_(s in S) r_s phi (s).
  $
  The right side is a finite sum, so it is defined; it is additive and $R$-linear because addition
  and scalar multiplication in $M$ satisfy the module axioms, and
  $overline(phi) (e_s) = phi (s)$. If $psi$ is linear with $psi (e_s) = phi (s)$ for all $s$, then
  $
    psi (sum r_s e_s) &= sum r_s psi (e_s) \
                 &= sum r_s phi (s),
  $
  so $psi = overline(phi)$: existence
  and uniqueness. The resulting bijection is $psi |-> U psi compose eta_S$. For any linear map
  $h : M -> N$ one has $U (h compose psi) compose eta_S = U h compose (U psi compose eta_S)$,
  which is naturality in $M$. For a map $u : S' -> S$, naturality in $S$ follows from
  $U (F u) compose eta_(S') = eta_S compose u$, since $F u$ takes $e_s$ to $e_(u(s))$.
  This is the adjunction $F tack.l U$ of @co3-def-syn-adjunction.

  *(b) The counit for $M = ZZ slash 6$ and $M = ZZ$.* Here $R = ZZ$, so $F$ is the free abelian
  group. For $M = ZZ slash 6$ the underlying set is ${0, 1, dots, 5}$ and
  $F U M tilde.equiv ZZ^6$ with basis $e_0, dots, e_5$; the counit is $e_k |-> k$, that is the map modulo $6$:
  $
    sum_k a_k e_k |-> a_1 + 2 a_2 + 3 a_3 + 4 a_4 + 5 a_5,
  $
  It is surjective because
  $e_1 |-> 1$, and it is not injective because $e_0 != 0$ and $e_0 |-> 0$. Note also that $F U M$ is
  torsion-free of rank $6$ while $M$ has torsion, so no isomorphism is possible. For $M = ZZ$ the underlying set is $ZZ$, and its free module is:
  $
    F U M = plus.big_(n in ZZ) ZZ e_n
  $
  It has countable rank; the counit is $e_n |-> n$, surjective because $e_1 |-> 1$, and not injective because
  $e_0 != 0$ and $e_0 |-> 0$.

  *(c) The counit never decides freeness.* For any nonzero ring $R$ and any $R$-module $M$ the set
  $U M$ is nonempty, so $F U M$ has a basis element $e_0$ indexed by $0 in M$; then $e_0 != 0$ and
  $epsilon_M (e_0) = 0$. The counit is surjective, since $epsilon_M (e_m) = m$, but it is not
  injective for $R != 0$; when $R = 0$, the only module and its free module are zero, so it is an
  isomorphism. The map $m |-> e_m$ is only a section of the underlying set map, not generally an
  $R$-linear section: for $R = ZZ$ and $M = ZZ slash 6 ZZ$, any linear map from $M$ to the free
  abelian group $F U M$ sends $overline(1)$ to a torsion element and hence to $0$. Freeness is
  therefore not the statement that the
  counit is invertible. The correct statement is $M tilde.equiv F S$ for some set $S$, equivalently: there is
  a subset $B subset.eq U M$ such that the linear map $F B -> M$ induced by the inclusion is
  bijective, and then $B$ is a basis. The unit, not the counit, is what the table of
  #part-ref(<co3-sec-syn-adjunctions>, [the adjunction comparison in Part V's synthesis]) shows to be injective: a generator is never a relation, whereas the
  kernel of $epsilon_M$ consists of the relations among *all* the elements of $M$, so it is huge
  for every nonzero module.
]

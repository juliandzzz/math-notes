#import "/notes/common/template.typ": (
  definition,
  example,
  exercise,
  key-idea,
  prerequisites,
  proof,
  recall,
  reference-note,
  remark,
  theorem,
)
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/10-algebraic-geometry/lib.typ": reading-guide

= Projective Spaces and Elementary Projective Varieties <ag-unit-projective>

In the affine plane $A^2 (k)$, two distinct lines meet in a single point *unless* they are parallel---and a
hyperbola $x y = 1$ runs off toward two asymptotes without ever closing into a complete curve. Even more
tellingly, in @ag-c7-ex-projective-line we glued two affine lines along $s = 1 slash t$ and watched a single
missing point $[0 : 1]$ appear at infinity to close up the line.

How do we construct projective $n$-space $P^n (k)$ systematically for all $n >= 0$ by adjoining points at
infinity? How do homogeneous equations and formulas work with coordinates that are defined only up to scale,
and how do standard affine charts let us study projective conics, lines at infinity, and even the blowup of a
base point using elementary coordinate algebra? Throughout this chapter, $k$ is a
field, and projective space $P^n (k)$ is treated through classical $k$-valued points and homogeneous equations.
Scheme-theoretic $upright("Proj")$ and the projective Nullstellensatz are deferred to the Extended Notes;
point-set statements below do not identify projective algebraic sets with arbitrary homogeneous ideals.

#prerequisites[
  - *Formal Part IV Core:* Vector spaces, one-dimensional subspaces, and polynomial rings $k[X_0, dots, X_n]$,
    from #part-ref(<co3-unit-rings>, [Part IV, Chapter 2]) and
    #part-ref(<co3-unit-modules>, [Part IV, Chapter 3]).
  - *Formal Part X Core:* Classical affine algebraic sets, coordinate rings, and polynomial maps
    (@ag-c6-def-affine, @ag-c6-def-map), and the two-chart scheme $P^1_k$ (@ag-c7-ex-projective-line).
  - *Informal intuition (for motivation only):* Perspective projection from the eye at the origin in $RR^3$ onto
    a viewing plane, and vanishing points where parallel lines meet on the horizon.
]

#reading-guide((
  (
    [Projective space and affine charts],
    [Stacks Project, *Constructions of Schemes*, Ch. 27, #("\u{00A7}")#("\u{00A7}")8, 12--14; Vakil, *The Rising Sea* (21 Oct 2025), #("\u{00A7}")#("\u{00A7}")4.1, 4.3--4.5],
    [@ag-c8-def-charts],
  ),
  (
    [Homogeneous equations and coordinate rings],
    [Stacks Project, Ch. 27, #("\u{00A7}")#("\u{00A7}")12--14; Vakil, #("\u{00A7}")#("\u{00A7}")4.5, 9.3],
    [@ag-c8-def-equations],
  ),
  (
    [The projective line and conic examples],
    [Stacks Project, Ch. 27, #("\u{00A7}")#("\u{00A7}")8, 12--14; Vakil, #("\u{00A7}")#("\u{00A7}")4.5, 9.3],
    [@ag-c8-ex-conic],
  ),
))

== Projective Points and Standard Charts <ag-c8-sec-charts>

Every point $(a_1, dots, a_n) in k^n$ spans a unique line through the origin in $k^(n+1)$---namely the line
through $(1, a_1, dots, a_n)$---and the remaining lines lying inside the hyperplane $x_0 = 0$ furnish the
missing "points at infinity." Viewing *all* one-dimensional subspaces of $k^(n+1)$ on equal footing removes the
distinction between finite points and infinity.

#recall("The two-chart projective line")[
  In @ag-c7-ex-projective-line, gluing $upright("Spec")(k[t])$ and $upright("Spec")(k[s])$ along $D(t)$ and
  $D(s)$ via $s = 1 slash t$ produced $P^1_k$, whose $k$-points consist of the affine line $t in k$ together
  with a single extra point where $t = infinity$ ($s = 0$).
]

#definition("Projective space and homogeneous coordinates")[
  For $n >= 0$, define $P^n (k)$ to be the set of one-dimensional linear subspaces of $k^(n+1)$. Equivalently,
  it is the quotient of $k^(n+1) without {0}$ by nonzero scalar scaling:
  $
    P^n (k) = (k^(n+1) without {0}) slash (~), quad x ~ y <==> exists lambda in k^times, y = lambda x.
  $
  The class of $(x_0, dots, x_n)$ is written $[x_0 : dots : x_n]$; its entries are *homogeneous coordinates*,
  defined only up to a common nonzero scalar.
] <ag-c8-def-projective-space>

Because homogeneous coordinates are only defined up to scaling, an individual coordinate $x_i$ has no numerical
value at a point $[x] in P^n (k)$---yet the condition $x_i = 0$ vs. $x_i != 0$ *is* invariant under multiplying
by $lambda in k^times$.

#example("Projective space remembers directions, not vectors")[
  For any $a in k$ and $lambda in k^times$, the vectors $(1, a)$ and $(lambda, lambda a)$ span the same line and
  determine the same point $[1 : a] = [lambda : lambda a]$ of $P^1 (k)$. If $k = FF_2$ has two elements, there
  are exactly three one-dimensional subspaces of $FF_2^2$, hence three points of $P^1 (FF_2)$: $[1 : 0]$,
  $[0 : 1]$, and $[1 : 1]$. Over any field, $(0, dots, 0)$ is excluded because it spans no line.
] <ag-c8-ex-points>

On the locus where $x_i != 0$, dividing through by $x_i$ picks a unique normalized representative whose $i$-th
coordinate is $1$. This covers $P^n (k)$ by $n + 1$ copies of affine $n$-space.

#definition("Standard affine charts")[
  For $0 <= i <= n$, let $U_i = {[x_0 : dots : x_n] in P^n (k) : x_i != 0}$. The ratios $x_j slash x_i$ for
  $j != i$ identify $U_i$ with affine $n$-space $A^n (k)$. On $U_i inter U_j$, write $u_l = x_l slash x_i$ in
  the $i$-chart and $v_l = x_l slash x_j$ in the $j$-chart. The transition is
  $
    v_i &= 1 slash u_j, \
    v_l &= u_l slash u_j quad (l != i, j), \
    v_j &= 1.
  $
] <ag-c8-def-charts>

The charts cover $P^n (k)$ because every nonzero vector has at least one nonzero coordinate. In particular,
$P^1 (k)$ consists of $U_0 = {[1 : t] : t in k}$ together with $[0 : 1]$ outside it; on $U_1$,
$s = x_0 slash x_1$ satisfies $s = 1 slash t$ on $U_0 inter U_1$, matching the transition law of
@ag-c7-ex-projective-line.

#example("Parallel lines meet at infinity in P\u{00B2}(k)")[
  Inside $P^2 (k)$ with homogeneous coordinates $[X : Y : Z]$, view $U_2 = {Z != 0}$ as the affine plane
  $(x, y) = (X slash Z, Y slash Z)$, and call $L_infinity = {Z = 0}$ the *line at infinity*. Two distinct
  parallel lines $y = m x + b_1$ and $y = m x + b_2$ ($b_1 != b_2$) in $U_2$ extend to the projective lines
  $Y = m X + b_1 Z$ and $Y = m X + b_2 Z$. Solving both together forces $(b_1 - b_2) Z = 0$, hence $Z = 0$ and
  $Y = m X$: the two lines meet at the unique point $[1 : m : 0] in L_infinity$, their shared slope direction.
] <ag-c8-ex-parallel-lines>

== Homogeneous Equations and Coordinate Rings <ag-c8-sec-equations>

An inhomogeneous equation can fail to define a subset of $P^n (k)$: over any field with $op("char")(k) != 2$,
the polynomial $X - Z^2$ vanishes at $(1, 0, 1)$ but takes the value $2 - 4 = -2 != 0$ at the equivalent
representative $(2, 0, 2)$. More generally, for any $lambda in k without {0, 1}$, the representative
$(lambda, 0, lambda)$ yields $lambda - lambda^2 != 0$. Over $FF_2$, scaling on $FF_2$-points is trivial
because $FF_2^times = {1}$. Homogeneity guarantees scale-invariant vanishing over $k$ and every extension of $k$,
and supplies the graded equations used to define projective subschemes.

#definition("Projective algebraic set and homogeneous coordinate ring")[
  A polynomial $F in k[X_0, dots, X_n]$ is *homogeneous of degree* $d$ if every monomial occurring in it has
  total degree $d$. A *projective algebraic set* is a subset $X subset.eq P^n (k)$ cut out by a collection
  $cal(F)$ of homogeneous polynomials:
  $ X = {[x] in P^n (k) : forall F in cal(F), F(x) = 0}. $
  This is well-defined because $F(lambda x) = lambda^d F(x)$.

  The *homogeneous vanishing ideal* $I(X)$ is the ideal generated by all homogeneous polynomials vanishing on
  every point of $X$:
  $ I(X) = ({F in k[X_0, dots, X_n] "homogeneous" : forall [x] in X, F(x) = 0}). $
  The *homogeneous coordinate ring* is $k[X_0, dots, X_n] slash I(X)$, graded by polynomial degree.
] <ag-c8-def-equations>

Distinct homogeneous ideals can cut out the same projective algebraic set: the irrelevant ideal
$(X_0, dots, X_n)$ defines the empty set in $P^n (k)$, and saturating an ideal leaves its zero locus unchanged.
Recovering projective schemes from homogeneous ideals therefore requires excising the irrelevant ideal in
$upright("Proj")$ (Extended Notes).

#example("A projective line from two affine lines")[
  Glue $upright("Spec")(k[t])$ and $upright("Spec")(k[s])$ along their punctured opens $D(t)$ and $D(s)$ by
  $s = 1 slash t$. This is the same two-chart scheme construction used for $P^1_k$ in the preceding chapter. Its
  $k$-valued points identify with $P^1 (k)$: the $t$ chart gives $[1 : t]$, and the omitted point is $[0 : 1]$.
  The transition $s = 1 slash t$ is exactly the chart transition derived above.
] <ag-c8-ex-projective-line>

On each affine chart $U_i$, setting $X_i = 1$ dehomogenizes a projective equation into an ordinary affine
equation. Watching the conic $X Z = Y^2$ across the charts $U_0$ and $U_2$ shows how projective curves glue
together.

#theorem("The standard conic parametrization")[
  The map
  $ nu : P^1 (k) -> P^2 (k), quad [s : t] |-> [s^2 : s t : t^2] $
  is well-defined and its image is exactly the projective algebraic set
  $ C = {[X : Y : Z] in P^2 (k) : X Z = Y^2}. $
  It gives an isomorphism of classical algebraic varieties $P^1 -> C$.
] <ag-c8-thm-conic>

*Proof strategy.* Verify scale invariance and nonvanishing of $[s^2 : s t : t^2]$, check $X Z = Y^2$ on the
image, and construct an explicit inverse on two open patches $X != 0$ and $Z != 0$ covering $C$---showing that
in affine coordinates $U_0$ and $U_2$, each patch of $C$ is a parabola isomorphic to $A^1 (k)$.

#proof[
  Scaling $(s, t)$ by $lambda != 0$ scales all three displayed coordinates by $lambda^2$, so the formula depends
  only on $[s : t]$. At least one of $s^2, t^2$ is nonzero, so the output is a projective point. Its
  coordinates satisfy $X Z = (s^2)(t^2) = (s t)^2 = Y^2$.

  Conversely, if $[X : Y : Z]$ satisfies $X Z = Y^2$ and $X != 0$, then
  $ [X : Y : Z] = [1 : Y slash X : (Y slash X)^2] = nu([1 : Y slash X]). $
  If $X = 0$, the equation forces $Y = 0$, so the point is $[0 : 0 : 1] = nu([0 : 1])$. Thus the map is
  surjective onto $C$. On the patch $C inter U_0$ ($X != 0$, affine coordinates $y = Y slash X$, $z = Z slash X$
  satisfying $z = y^2$), its inverse is $[X : Y] = [1 : y]$; on $C inter U_2$ ($Z != 0$, affine coordinates
  $x = X slash Z$, $y = Y slash Z$ satisfying $x = y^2$), its inverse is $[Y : Z] = [y : 1]$. These formulas
  agree on the overlap $X, Z != 0$ because $X Z = Y^2$ gives $(Y slash X)([X : Y]) = [Y : Y^2 slash X] = [Y : Z]$,
  and both are regular in the corresponding affine coordinates. Hence they define an inverse algebraic map on
  the conic.
]

Neither inverse formula covers $C$ globally: $[X : Y]$ vanishes simultaneously at $[0 : 0 : 1] in C$, while
$[Y : Z]$ vanishes simultaneously at $[1 : 0 : 0] in C$; @ag-c8-def-polynomial-map below formalizes this
obstruction as the base locus of a tuple of homogeneous polynomials.

== Polynomial Formulas and Their Domains <ag-c8-sec-maps>

To map into $P^m (k)$, a tuple of polynomials $(F_0, dots, F_m)$ must rescale uniformly and never vanish
simultaneously at any point of the domain.

#definition("Homogeneous-polynomial map and base locus")[
  Let $X subset.eq P^n (k)$. Suppose $F_0, dots, F_m$ are homogeneous polynomials of the same degree $d$ on
  $k^(n+1)$. At a point $[x] in X$ where they are not all zero, the formula
  $ [x_0 : dots : x_n] |-> [F_0 (x) : dots : F_m (x)] $
  is independent of the representative: scaling $x$ by $lambda$ scales every output coordinate by the same
  $lambda^d$. The *base locus on $X$* and global-definedness criterion are
  $
    "base locus on" X &= {[x] in X : F_0 (x) = dots = F_m (x) = 0}, \
    "defined on all of" X &<==> forall [x] in X, exists i in {0, dots, m}, F_i (x) != 0.
  $
  When the base locus is nonempty, the formula is defined only on its complement in $X$.
] <ag-c8-def-polynomial-map>

#example("Base-locus tests and resolving a point by blowing up")[
  + *Empty base locus:* For $F_0 = s^2$, $F_1 = s t$, $F_2 = t^2$, the common zero locus in $P^1 (k)$ is empty:
    if $s^2 = t^2 = 0$ in a field then $s = t = 0$, which is not a projective representative. Thus the conic
    map in @ag-c8-thm-conic is defined everywhere.
  + *A removable point vs. a genuine projection center:* The formula $[x : y] |-> [x^2 : x y]$ has base point
    $[0 : 1]$, yet dividing by $x$ away from $x = 0$ simplifies it to $[x : y]$ everywhere on $P^1 (k)$. By
    contrast, the projection $[X : Y : Z] |-> [X : Y]$ from $P^2 (k)$ to $P^1 (k)$ has base point
    $p = [0 : 0 : 1]$; whether it can be extended depends on what kind of map is required.
    - *Over $k = CC$ (Euclidean topology) or any infinite field:* Over $CC$, approaching $p$ along the line
      $Y = m X$ gives directional limit $[1 : m] in P^1 (CC)$, which depends on the slope $m$, so no Euclidean
      continuous extension exists. Inside $A^2 (k) times P^1 (k)$ with $(x, y) = (X slash Z, Y slash Z)$,
      the Euclidean closure (over $CC$)---and the Zariski closure over any infinite field $k$---of the graph on
      $U_2 without {0}$ is the incidence locus:
      $
        op("Bl")_0 (A^2 (k)) = {((x, y), [u : v]) in A^2 (k) times P^1 (k) : \
          quad x v = y u}.
      $
    - *Over a finite field such as $k = FF_2$:* The Zariski point-set topologies are discrete, so any value
      assigned at $p$ yields a continuous map, and the point-set closure of the graph is just the graph itself,
      without the exceptional fiber ${(0, 0)} times P^1 (FF_2)$. There is even an everywhere-defined formula on
      $FF_2$-points: with $delta = Z(Z+X)(Z+Y)$, the equal-degree tuple $[X^3 + delta : Y^3]$ agrees with
      $[X : Y]$ off $p$ and sends $p$ to $[1 : 0]$. Indeed $delta$ vanishes at all other $FF_2$-points.
    - *Scheme-theoretic blowup and non-regularity (every field $k$):* The rational map $(x, y) |-> [x : y]$ cannot
      extend to a regular morphism on any Zariski neighborhood of $(0, 0)$ in $A^2_k = upright("Spec")(k[x, y])$:
      writing its extension in the chart $[1 : g slash h]$ with $h(0, 0) != 0$ forces $h y = g x$ in $k[x, y]$,
      hence $x | h$, contradicting $h(0, 0) != 0$ (and the chart $[g slash h : 1]$ fails symmetrically). For
      infinite $k$, agreement on the $k$-points of a nonempty open gives the same polynomial identity by density,
      ruling out a classical regular extension as well.
      the *scheme-theoretic* closure of the graph over $A^2_k without {(0, 0)}$ gives the blowup scheme glued from
      two affine charts $upright("Spec")(k[x, t])$ ($y = x t$, where $t = v slash u$) and
      $upright("Spec")(k[y, s])$ ($x = y s$, where $s = u slash v$) via $t = 1 slash s$; over $(0, 0)$, this
      replaces the base point by the entire projective line $P^1_k$ of tangent directions over *every* field $k$.
] <ag-c8-ex-base-locus>

#remark("Why homogeneity and a common degree matter")[
  If degrees differ, scaling the input $x$ by $lambda in k^times$ rescales output coordinates by different powers
  of $lambda$, so the image point can depend on the chosen representative even away from any common zero. Equal
  degrees guarantee scale invariance; over $FF_q$-points, degrees congruent modulo $q-1$ also suffice. An empty
  base locus guarantees the output vector is nonzero everywhere on $X$.
] <ag-c8-rem-domain>

#key-idea[
  Projective space $P^n (k)$ classifies one-dimensional subspaces of $k^(n+1)$ via homogeneous coordinates
  $[x_0 : dots : x_n]$, unifying finite affine points with directions at infinity and gluing $n + 1$ standard
  affine charts $U_i = {x_i != 0}$. Homogeneous equations and common-degree tuples of projective coordinates
  guarantee scale invariance wherever the formula is defined. The blowup example resolves a genuine base point
  by closing the graph scheme-theoretically (or taking the classical closure over $CC$).
]

#reference-note[
  The projective Nullstellensatz and saturated-ideal correspondence are stated in the Extended Notes at
  @ag-extA-thm-projective-nullstellensatz. Projective space, its standard charts, and elementary projective
  examples are developed in Stacks Project, *Constructions of Schemes*, Ch. 27, Tag 01LE, #("\u{00A7}")#("\u{00A7}")8, 12--14, and
  Vakil, *The Rising Sea*, official author notes, 21 October 2025, #("\u{00A7}")#("\u{00A7}")4.5 and 9.3. This chapter uses only
  classical point sets and homogeneous equations; scheme-theoretic $upright("Proj")$ and the projective
  Nullstellensatz are deferred.
]

== Exercises <ag-c8-sec-exercises>

#exercise("(foundational) Use a standard chart")[
  In $P^2 (k)$, describe the chart $U_1$ using the affine coordinates $u_0=X_0 slash X_1$ and
  $u_2=X_2 slash X_1$. Write the transition to $U_0$ on the overlap, and specify the open condition for that
  overlap in each chart.
] <ag-c8-ex-foundational>

#exercise("\u{25C6} A line in projective space")[
  Show that the subset $X_2=0$ of $P^2 (k)$ is a projective line. Give its two standard affine charts and compute
  their transition map.
] <ag-c8-ex-line>

#exercise("A homogeneous equation")[
  Prove that $X_0^2+X_1 X_2=0$ defines a projective algebraic set in $P^2 (k)$. Explain why testing the equation
  on one representative of a projective point suffices.
] <ag-c8-ex-homogeneous>

#exercise("\u{25C6} Verify the conic inverse")[
  Check that the inverse formulas $[X:Y]$ on $X != 0$ and $[Y:Z]$ on $Z != 0$ agree where both are defined on
  $X Z=Y^2$. Express each inverse in the affine chart coordinates and verify directly that it composes with
  $[s:t] |-> [s^2:s t:t^2]$ to the identity.
] <ag-c8-ex-conic>

#exercise("Find the base locus")[
  For the homogeneous formulas $[x:y:z] |-> [x z:y z:z^2]$, determine the base locus in $P^2 (k)$ and state
  exactly on which open subset the formula defines a map to $P^2 (k)$.
] <ag-c8-exer-base-locus>

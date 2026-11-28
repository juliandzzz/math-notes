#import "/notes/common/template.typ": definition, theorem, proposition, corollary, example, remark, proof, proof-sketch, exercise
#import "/notes/common/template.typ": pdf-math-break, pdf-math-align
= Higher Homotopy, Cohomology and Further Homology <p5-note-higher-homotopy>
Chapter 3 constructs $pi_1$. One dimension higher the groups $pi_n$ are abelian for $n >= 2$, detect homotopy type on CW
complexes, are constrained by homology and fit in the exact sequence of a fibration; cohomology adds a graded ring and,
on closed orientable manifolds, Poincar#("\u{00E9}") duality. Proofs are complete only for short results; the large theorems carry
their hypotheses, a proof idea and a source, and are not claimed proved here (Hatcher #("\u{00A7}")4.1, #("\u{00A7}")4.2, #("\u{00A7}")2.2, #("\u{00A7}")3).

== Higher Homotopy Groups <co4-xa-sec-higher>

#definition("Higher homotopy groups")[
  For a based space $(X, x_0)$ and $n >= 1$, $pi_n (X, x_0)$ is the set of homotopy classes of maps
  $(I^n, partial I^n) -> (X, x_0)$ fixing $partial I^n$; this is $[(S^n, s_0), (X, x_0)]$ because
  $I^n \/ partial I^n tilde.equiv S^n$. For $1 <= i <= n$, $f dot.c_i g$ is $f$ on the half $t_i <= 1\/2$ and $g$
  reparametrized on $t_i >= 1\/2$. For $n = 0$, $pi_0 (X, x_0)$ is the pointed set of path components.
] <co4-xa-def-pi-n>

#theorem([$pi_n$ is abelian for $n >= 2$])[
  For every based space $(X, x_0)$ and $n >= 2$, $dot.c_n$ is a group structure on $pi_n (X, x_0)$ and this group is abelian.
] <co4-xa-thm-pi-n-abelian>
#proof[
  *Eckmann--Hilton.* If a set has operations $bullet, ast.op$ with a common two-sided identity $e$ and
  $(a bullet b) ast.op (c bullet d) = (a ast.op c) bullet (b ast.op d)$, then $(e, a, b, e)$ gives:
  $
    a ast.op b &= (e bullet a) ast.op (b bullet e) \
          &= (e ast.op b) bullet (a ast.op e) \
          &= b bullet a,
  $
  and $(a, e, e, b)$ gives:
  $
    a ast.op b &= (a bullet e) ast.op (e bullet b) \
          &= (a ast.op e) bullet (e ast.op b) \
          &= a bullet b.
  $
  The operations agree and are commutative. For $i != j$, $dot.c_i$ and $dot.c_j$ obey the interchange law on
  the nose, both composites sending a point to $f$, $g$, $h$ or $k$ according to which half of coordinates $i$ and $j$
  it lies in. Associativity and the identity follow by reparametrization. Reflection in coordinate $i$ gives the inverse:
  concatenation with the reflection backtracks in that coordinate, and shrinking the backtrack gives a homotopy rel
  boundary to the constant map. Hence all $dot.c_i$ are the same abelian group law; take $i = n$.
]

Likewise $[phi] |-> [f compose phi]$ is natural, and $pi_n (S^n, s_0) tilde.equiv ZZ$ (Hatcher #("\u{00A7}")2.2).

== Weak Equivalences and Whitehead's Theorem <co4-xa-sec-whitehead>

#definition([$n$-connected; weak equivalence])[
  A non-empty space is *$n$-connected* ($n >= 0$) if every map $S^k -> X$ with $k <= n$ is nullhomotopic. A map
  $f : X -> Y$ is a *weak homotopy equivalence* if $pi_0 (f)$ is a bijection and
  $pi_n (f) : pi_n (X, x_0) -> pi_n (Y, f (x_0))$ is an isomorphism for all $x_0 in X$ and $n >= 1$.
] <co4-xa-def-weak-equivalence>

#theorem("Whitehead")[
  Let $X, Y$ be connected CW complexes and $f : X -> Y$ induce isomorphisms
  $pi_n (f) : pi_n (X, x_0) -> pi_n (Y, f (x_0))$ for all $n >= 1$. Then $f$ is a homotopy equivalence; if $f$ is the
  inclusion of a subcomplex, $X$ is a deformation retract of $Y$.
] <co4-xa-thm-whitehead>
#proof-sketch[
  The missing ingredient is the *compression lemma* (Hatcher Lemma 4.6): for a CW pair $(X, A)$ and a pair $(Y, B)$
  with $B != emptyset$ and $pi_n (Y, B, y_0) = 0$ for all $y_0 in B$ and all $n$ with $X - A$ having $n$-cells, every
  map $(X, A) -> (Y, B)$ is homotopic rel $A$ into $B$; it is proved cell by cell from the homotopy extension
  property. For a subcomplex inclusion, the long exact sequence of the pair gives vanishing relative homotopy, and
  compression applied to the identity of the pair produces the homotopy rel the subcomplex. For a general map $f$,
  replace it by a cellular approximation and apply the inclusion case to $X$ inside its mapping cylinder. The mapping
  cylinder deformation retracts onto $Y$. Hatcher #("\u{00A7}")4.1 gives the details.
]

#corollary("Weak equivalences between CW complexes")[
  A weak homotopy equivalence between CW complexes is a homotopy equivalence.
] <co4-xa-cor-whitehead-cw>
#proof[
  If $X = emptyset$, then $pi_0 (f)$ being bijective forces $Y = emptyset$, and the empty map is a homotopy equivalence. Otherwise, each path component of a CW complex is a union of cells, hence open and closed and itself a connected CW complex; thus $X = union.sq_(alpha in pi_0 (X)) X_alpha$ and $Y = union.sq_(beta in pi_0 (Y)) Y_beta$ as topological disjoint unions. Because $pi_0 (f) : pi_0 (X) -> pi_0 (Y)$ is a bijection, $f$ restricts on each component $X_alpha$ to a map $f_alpha : X_alpha -> Y_(pi_0 (f)(alpha))$ between connected CW complexes. Since every map from $S^n$ or $I^n$ based in $X_alpha$ (or $Y_(pi_0 (f)(alpha))$) lands in that path component, $pi_n (f_alpha)$ agrees with $pi_n (f)$ at every basepoint $x_0 in X_alpha$ and is an isomorphism for all $n >= 1$. By @co4-xa-thm-whitehead, each $f_alpha$ admits a homotopy inverse $g_alpha : Y_(pi_0 (f)(alpha)) -> X_alpha$ with homotopies $H_alpha : g_alpha compose f_alpha tilde.eq "id"_(X_alpha)$ and $K_alpha : f_alpha compose g_alpha tilde.eq "id"_(Y_(pi_0 (f)(alpha)))$. Because the path components are disjoint open sets, $g = union.sq_alpha g_alpha : Y -> X$, $H = union.sq_alpha H_alpha$, and $K = union.sq_alpha K_alpha$ are continuous and make $g$ a homotopy inverse to $f$.
]

== Fibrations and the Long Exact Sequence <co4-xa-sec-fibration>

#definition("Serre fibration")[
  $p : E -> B$ has the *homotopy lifting property* with respect to $Z$ if every commuting square $Z -> E$,
  $Z times I -> B$ extending $Z times {0} -> B$ has a diagonal $Z times I -> E$. It is a *Serre fibration* if this holds
  for every $D^k times {0} -> D^k times I$. The *fiber* over $b_0$ is $F = p^(-1) (b_0)$.
] <co4-xa-def-fibration>

#theorem("Exact sequence of a fibration")[
  Let $p : E -> B$ be a Serre fibration with $B$ path-connected and $E$ non-empty, $b_0 in B$, $e_0 in F$. Then
  $
    #pdf-math-align dots -> pi_n (F, e_0) -> pi_n (E, e_0) -> pi_n (B, b_0) #pdf-math-break
    #pdf-math-align ->^partial pi_(n-1) (F, e_0) -> dots -> pi_1 (B, b_0) -> pi_0 (F) -> pi_0 (E) -> 0
  $
  is exact, with group homomorphisms through $pi_1 (B, b_0)$ and pointed-set maps thereafter. At the transition, the
  image of $pi_1 (E, e_0)$ is the preimage of the distinguished element of $pi_0 (F)$.
] <co4-xa-thm-fibration-les>
#proof-sketch[
  Path lifting makes $pi_0 (E) -> pi_0 (B)$ surjective (for path-connected $B$, it makes $pi_0 (F) -> pi_0 (E)$
  surjective, identifying the fiber of $pi_0 (E) -> pi_0 (B)$ over $[b_0]$ with the $pi_1 (B, b_0)$-orbits of
  $pi_0 (F)$) and defines $partial$; exactness is the homotopy lifting property for
  $D^n times {0} -> D^n times I$: homotopies relift, a lift on $partial D^n$ extends over $D^n$ exactly when the class
  dies in the fiber, and a lift of $S^n$ into $E$ is null in $B$ exactly when it comes from $F$. Hatcher #("\u{00A7}")4.2 treats
  bundles, #("\u{00A7}")4.3 the general case.
]

== The Hurewicz Theorem <co4-xa-sec-hurewicz>

#definition("Hurewicz map")[
  For $n >= 1$, $h_n : pi_n (X, x_0) -> H_n (X; ZZ)$ sends $[f]$ to $H_n (f) (iota_n)$, where $iota_n in H_n (S^n; ZZ)$
  is the preferred generator. It is natural: for based $g : X -> Y$, $H_n (g) compose h_n = h_n compose pi_n (g)$. For
  $n = 1$, $h_1$ is the abelianization followed by the identification $pi_1 (X, x_0)^"ab" tilde.equiv H_1 (X_0; ZZ)$
  and the inclusion into $H_1 (X; ZZ)$, where $X_0$ is the path component of $x_0$.
] <co4-xa-def-hurewicz>

#theorem("Hurewicz")[
  (a) If $X$ is $(n-1)$-connected with $n >= 2$, then $H_i (X; ZZ) = 0$ for $0 < i < n$ and
  $h_n : pi_n (X, x_0) -> H_n (X; ZZ)$ is an isomorphism. (b) If $(X, A)$ is $(n-1)$-connected with $n >= 2$, $A$ non-empty
  and simply connected, then $H_i (X, A; ZZ) = 0$ for $i < n$ and $h_n : pi_n (X, A, x_0) -> H_n (X, A; ZZ)$ is an
  isomorphism.
] <co4-xa-thm-hurewicz>
#proof-sketch[
  In the absolute case, the proof uses a CW model with one $0$-cell and no cells in degrees $1, dots, n-1$. The
  $n$-skeleton is a wedge of $n$-spheres, with the same generators for $pi_n$ and $H_n$. The attaching maps of
  $(n+1)$-cells impose relations in both groups; higher cells do not affect either group. The relative case uses
  relative CW approximation and cellular arguments; see Hatcher #("\u{00A7}")4.2 for both proofs.
  Consequently, for simply connected $X$, vanishing $H_i (X; ZZ)$ for $0 < i < n$ forces $pi_i (X) = 0$ for
  $0 < i < n$ and gives $pi_n (X) tilde.equiv H_n (X; ZZ)$ for $n >= 2$.
]

== Cellular Homology, Cohomology and Universal Coefficients <co4-xa-sec-cellular>

#definition("Cellular chain complex")[
  For a CW complex $X$ with skeleta $X^n$, $C_n^"CW" (X) = H_n (X^n, X^(n-1); ZZ)$ is free on the oriented $n$-cells
  $e_alpha^n$, and $d_n$ is the boundary map of the triple $(X^n, X^(n-1), X^(n-2))$. In degree $1$, this sends an
  oriented edge to its terminal vertex minus its initial vertex. For $n >= 2$, if $phi_alpha : S^(n-1) -> X^(n-1)$
  attaches $e_alpha^n$ and $q_beta$ collapses the complement of the open cell $e_beta^(n-1)$ to a point, then:
  $
    d_n (e_alpha^n) &= sum_beta op("deg") (q_beta compose phi_alpha) e_beta^(n-1)\
    d_(n-1) d_n &= 0.
  $

] <co4-xa-def-cellular>

#theorem("Cellular homology computes singular homology")[
  For every CW complex $X$ and $n >= 0$, $H_n (C_*^"CW" (X)) tilde.equiv H_n (X; ZZ)$ naturally; for a CW pair, the complex of
  cells of $X - A$ computes $H_n (X, A; ZZ)$.
] <co4-xa-thm-cellular>
#proof-sketch[
  The empty complex is immediate. Otherwise, for $n >= 1$, $X^n \/ X^(n-1)$ is a wedge of $n$-spheres, so
  $H_k (X^n, X^(n-1)) = 0$ for $k != n$; for $n = 0$ this follows directly from discreteness of $X^0$.
  The pair sequences of $(X^m, X^(m-1))$ give $H_k (X^n) = 0$ for $k > n$ and
  $H_k (X^n) tilde.equiv H_k (X)$ for $k < n$. Hence
  $j_n : H_n (X^n) -> H_n (X^n, X^(n-1)) = C_n^"CW" (X)$ is injective onto $op("ker") d_n$ (using injectivity of
  $j_(n-1)$ and $d_n = j_(n-1) compose partial_n$), and carries $op("im") partial_(n+1)$ onto $op("im") d_(n+1)$, where
  $partial_(n+1) : H_(n+1) (X^(n+1), X^n) -> H_n (X^n)$ is the boundary map of the $(n+1)$-cells. The exact sequence of
  $(X^(n+1), X^n)$ therefore gives
  $
    H_n (C_*^"CW" (X)) &= op("ker") d_n \/ op("im") d_(n+1) \
                     &tilde.equiv H_n (X^n) \/ op("im") partial_(n+1) \
                     &tilde.equiv H_n (X^(n+1)) \
                     &tilde.equiv H_n (X)
  $
  (Hatcher #("\u{00A7}")2.2).
]

#theorem("Universal coefficient theorem for cohomology")[
  Let $C$ be a chain complex of free abelian groups with $H_n = H_n (C)$, and $G$ an abelian group; write
  $H^n (C; G) = H^n (op("Hom") (C, G))$, the cohomology of the dual complex, and for a space
  $H^n (X; G) = H^n (C_* (X); G)$. Then
  $ 0 -> op("Ext")_ZZ^1 (H_(n-1), G) -> H^n (C; G) -> op("Hom") (H_n, G) -> 0 $
  is exact, natural in $C$ and $G$, and split, but the splitting is not natural.
] <co4-xa-thm-uct>

#example([Cohomology of $RR P^2$])[
  Here $H_0 = ZZ$, $H_1 = ZZ \/ 2$, $H_2 = 0$. Since $op("Ext") (ZZ, G) = 0$ and $op("Ext") (ZZ \/ n, G) tilde.equiv G \/ n G$, the
  theorem gives $H^0 tilde.equiv ZZ$, $H^1 tilde.equiv op("Ext") (ZZ, ZZ) = 0$ and $H^2 tilde.equiv op("Ext") (ZZ \/ 2, ZZ) = ZZ \/ 2$. With $ZZ \/ 2$
  coefficients all three are $ZZ \/ 2$, and the square of the degree-$1$ generator is the degree-$2$ one, so the ring is
  $ ZZ \/ 2 [alpha] \/ (alpha^3). $
] <co4-xa-ex-rp2>

== Poincar#("\u{00E9}") Duality <co4-xa-sec-poincare>

#definition("Closed manifold, orientation, fundamental class")[
  A *closed $n$-manifold* is a compact Hausdorff space with a countable base, locally homeomorphic to $RR^n$. For a
  commutative ring $R$ with identity, an *$R$-orientation at $x$* is a generator of $H_n (M, M - {x}; R) tilde.equiv R$, an
  *$R$-orientation* is a consistent choice for all $x$, and $M$ is *$R$-orientable* if one exists. A *fundamental class*
  is $[M] in H_n (M; R)$ mapping to the generator in each $H_n (M, M - {x}; R)$; a closed connected $R$-orientable
  $n$-manifold has one (Hatcher Theorem 3.26).
] <co4-xa-def-orientation>

#theorem("Poincar\u{00E9} duality")[
  Let $M$ be a closed $R$-orientable $n$-manifold with fundamental class $[M]$. Then the cap product
  $D : H^k (M; R) -> H_(n-k) (M; R)$, $D (alpha) = [M] frown alpha$, is an isomorphism for every $k$.
] <co4-xa-thm-poincare>
#proof-sketch[
  Existence of $[M]$ is Theorem 3.26. The local duality calculation on $RR^n$ uses compactly supported cohomology:
  $H_c^k (RR^n; R) tilde.equiv H_(n-k) (RR^n; R)$. Mayer--Vietoris and passage to unions extend local duality to
  manifolds; for compact $M$, compactly supported cohomology agrees with ordinary cohomology. Hatcher
  #("\u{00A7}")3.3 gives both arguments; neither is proved here.
]

== Exercises <co4-xa-sec-exercises>

#exercise("Products")[(foundational) Show that the projections induce isomorphisms
  $pi_n (X times Y) tilde.equiv pi_n (X) times pi_n (Y)$ for $n >= 1$ and $pi_0 (X times Y) tilde.equiv pi_0 (X) times pi_0 (Y)$ of pointed
  sets; deduce $pi_1 (T^2) tilde.equiv ZZ^2$.] <co4-xa-exer-product>

#exercise("Cellular chains of the torus")[Compute the cellular complex and homology of $T^2$ from its standard CW
  structure with one $0$-cell, two $1$-cells and one $2$-cell, and check against @co4-xa-thm-cellular.] <co4-xa-exer-torus>

#exercise("Weak equivalences")[Give an example showing that a continuous map $f : X -> Y$ inducing isomorphisms
  $pi_n (f) : pi_n (X, x_0) -> pi_n (Y, f (x_0))$ for every $x_0 in X$ and $n >= 1$ need not be a weak homotopy
  equivalence (e.g., an inclusion of a point into a discrete two-point space, where $pi_0 (f)$ fails to be
  bijective), and identify where @co4-xa-thm-whitehead uses the CW hypothesis.] <co4-xa-exer-whitehead>

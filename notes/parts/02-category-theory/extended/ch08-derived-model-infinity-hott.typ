#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Derived Categories, Model Categories, Infinity-Categories, and Homotopy Type Theory <p2-note-derived-infinity-hott>

Ordinary category theory treats isomorphism as the finest meaningful notion of sameness. Yet across homological algebra, algebraic topology, and type theory, the objects of primary interest are compared by *weak equivalences* that are not invertible on the nose: quasi-isomorphisms of chain complexes (#part-ref(<co4-u3-sec-complexes>, [Part V, Chapter 5])), weak homotopy equivalences of topological spaces (#part-ref(<co4-xa-sec-whitehead>, [Part V, Extended Note 1])), and homotopy equivalences of types (#part-ref(<ch07-sec-dependent>, [Part III, Chapter 5])). Formally inverting such morphisms inside a $1$-category often loses control of morphisms, limits, and functoriality unless the higher homotopies witnessing equivalence are preserved or systematically managed.

This note develops the four modern architectures built to solve that problem, in order of increasing structural fidelity: *triangulated and derived categories* (Verdier), which invert quasi-isomorphisms while remembering mapping cones; *Quillen model categories*, which axiomatize lifting, factorization, and homotopy to compute localizations and derived functors; *quasicategories* (Boardman--Vogt, Joyal, Lurie), which encode $(infinity, 1)$-categories with full mapping spaces and homotopy limits; and *Homotopy Type Theory* (Martin-L#("\u{00F6}")f, Awodey--Warren, Voevodsky), which internalizes $infinity$-groupoids directly into the foundational logic of dependent types via the Univalence Axiom.

== Triangulated Categories and the Derived Category $D(cal(A))$ <p2-dih-sec-derived>

Classical derived functors $L_n F$ and $R^n F$ (#part-ref(<p5-note-derived>, [Part V, Extended Note 3])) replace an object by a projective or injective resolution, apply $F$, and immediately take cohomology. Taking cohomology discards the chain-level data needed to compose derived functors cleanly (yielding spectral sequences in place of functor composition $R(G compose F) tilde.equiv R G compose R F$, which holds in $D(cal(A))$ once $F$ sends K-injective complexes --- or injective resolutions in the bounded-below setting --- to $G$-acyclic complexes). Grothendieck and Verdier resolved this by working directly in a category of complexes where quasi-isomorphisms become invertible.

#definition("Triangulated category")[
  A *triangulated category* $(cal(T), [1], Delta)$ consists of an additive category $cal(T)$, an additive autoequivalence $[1] : cal(T) -> cal(T)$ (the *shift* or *suspension* functor, with inverse $[-1]$ and iterates $[n]$), and a class $Delta$ of *distinguished triangles* of the form
  $
    X ->^u Y ->^v Z ->^w X[1]
  $
  satisfying the four Verdier axioms:
  + *(TR1)* Every identity morphism sits in a distinguished triangle $X ->^(op("id")_X) X -> 0 -> X[1]$; every morphism $u : X -> Y$ embeds in some distinguished triangle $X ->^u Y ->^v Z ->^w X[1]$; and any triangle isomorphic to a distinguished triangle (via a triple of isomorphisms $(f, g, h)$ making the three squares commute, with $f[1]$ on the right) is distinguished.
  + *(TR2) Rotation:* $X ->^u Y ->^v Z ->^w X[1]$ lies in $Delta$ if and only if $Y ->^v Z ->^w X[1] ->^(-u[1]) Y[1]$ lies in $Delta$.
  + *(TR3) Morphism extension:* Given distinguished triangles $X ->^u Y ->^v Z ->^w X[1]$ and $X' ->^(u') Y' ->^(v') Z' ->^(w') X'[1]$, and morphisms $f : X -> X'$, $g : Y -> Y'$ with $g compose u = u' compose f$, there exists a morphism $h : Z -> Z'$ (not necessarily unique) satisfying $h compose v = v' compose g$ and $f[1] compose w = w' compose h$.
  + *(TR4) Octahedral axiom:* Given composable morphisms $X ->^u Y ->^v Z$ and distinguished triangles
    $
      X ->^u Y ->^(i_1) C(u) ->^(p_1) X[1], quad Y ->^v Z ->^(i_2) C(v) ->^(p_2) Y[1], quad X ->^(v compose u) Z ->^(i_3) C(v compose u) ->^(p_3) X[1],
    $
    there exist morphisms $alpha : C(u) -> C(v compose u)$ and $beta : C(v compose u) -> C(v)$ forming a distinguished triangle
    $
      C(u) ->^alpha C(v compose u) ->^beta C(v) ->^(i_1[1] compose p_2) C(u)[1]
    $
    such that $(op("id")_X, v, alpha)$ is a morphism from the $u$-triangle to the $(v compose u)$-triangle and $(u, op("id")_Z, beta)$ is a morphism from the $(v compose u)$-triangle to the $v$-triangle.
] <p2-dih-def-triangulated>

The octahedral axiom is the homotopical analogue of the third isomorphism theorem $(Z slash X) slash (Y slash X) tilde.equiv Z slash Y$. Even before invoking (TR4), axioms (TR1)--(TR3) already force every distinguished triangle to generate long exact sequences.

#proposition("Cohomological functors and the long exact sequence")[
  Let $(cal(T), [1], Delta)$ be a triangulated category and $cal(A)$ an abelian category (#part-ref(<co4-u3-sec-abelian>, [Part V, Chapter 5])). Call an additive functor $H : cal(T) -> cal(A)$ *cohomological* if for every distinguished triangle $X ->^u Y ->^v Z ->^w X[1]$, the sequence $H(X) ->^(H(u)) H(Y) ->^(H(v)) H(Z)$ is exact in $cal(A)$, and write $H^n(X) := H(X[n])$. Then:
  + In every distinguished triangle $X ->^u Y ->^v Z ->^w X[1]$, all consecutive composites vanish: $v compose u = 0$, $w compose v = 0$, and $u[1] compose w = 0$.
  + For every object $W in cal(T)$, the representable functor $op("Hom")_cal(T)(W, -) : cal(T) -> "Ab"$ is cohomological (dually, $op("Hom")_cal(T)(-, W)$ is contravariantly cohomological).
  + Every cohomological functor $H : cal(T) -> cal(A)$ sends any distinguished triangle $X ->^u Y ->^v Z ->^w X[1]$ to a two-sided long exact sequence
    $
      dots -> H^(n - 1)(Z) ->^(H^(n - 1)(w)) H^n(X) ->^(H^n(u)) H^n(Y) ->^(H^n(v)) H^n(Z) ->^(H^n(w)) H^(n + 1)(X) -> dots.
    $
] <p2-dih-prop-les>

#proof[
  For (1), apply (TR3) to the pair $(op("id")_X, u)$ between the trivial distinguished triangle $X ->^(op("id")_X) X -> 0 -> X[1]$ (from (TR1)) and $X ->^u Y ->^v Z ->^w X[1]$. Since $u compose op("id")_X = u compose op("id")_X$, there exists $h : 0 -> Z$ such that $v compose u = h compose 0 = 0$. Applying the same argument to the rotated distinguished triangles given by (TR2) yields $w compose v = 0$ and $(-u[1]) compose w = 0$, hence $u[1] compose w = 0$.

  For (2), let $X ->^u Y ->^v Z ->^w X[1]$ be distinguished and let $W in cal(T)$. By (1), $v_* compose u_* = (v compose u)_* = 0$, so $op("im")(u_*) subset.eq ker(v_*)$. Conversely, suppose $g : W -> Y$ satisfies $v compose g = 0$. Rotating $W ->^(op("id")_W) W -> 0 -> W[1]$ once by (TR2) gives the distinguished triangle $W -> 0 -> W[1] ->^(-op("id")_(W[1])) W[1]$, and rotating $X ->^u Y ->^v Z ->^w X[1]$ once gives $Y ->^v Z ->^w X[1] ->^(-u[1]) Y[1]$. The morphisms $g : W -> Y$ and $0 : 0 -> Z$ satisfy $v compose g = 0 = 0 compose 0$, so (TR3) produces $h : W[1] -> X[1]$ such that $(-u[1]) compose h = g[1] compose (-op("id")_(W[1])) = -g[1]$, i.e., $u[1] compose h = g[1]$. Because $[1]$ is an equivalence, $h = f[1]$ for a unique $f : W -> X$, giving $u compose f = g$ and hence $g in op("im")(u_*)$.

  For (3), iterating (TR2) forward and backward produces distinguished triangles
  $
    X[n] ->^((-1)^n u[n]) Y[n] ->^((-1)^n v[n]) Z[n] ->^((-1)^n w[n]) X[n + 1],
  $
  $
    Y[n] ->^((-1)^n v[n]) Z[n] ->^((-1)^n w[n]) X[n + 1] ->^((-1)^(n + 1) u[n + 1]) Y[n + 1],
  $
  $
    Z[n] ->^((-1)^n w[n]) X[n + 1] ->^((-1)^(n + 1) u[n + 1]) Y[n + 1] ->^((-1)^(n + 1) v[n + 1]) Z[n + 1]
  $
  for every $n in ZZ$. Applying $H$ to these three families yields exactness at $H^n(Y)$, $H^n(Z)$, and $H^(n + 1)(X)$ respectively, since negating a morphism in an additive functor preserves both kernels and images.
]

The primary source of triangulated categories in algebra is the homotopy category of cochain complexes over an abelian category $cal(A)$.

#definition("Homotopy category K(A) and mapping cones")[
  Let $"Ch"(cal(A))$ be the category of cochain complexes $(X^bullet, d_X)$ in an abelian category $cal(A)$ ($d_X^n : X^n -> X^(n + 1)$, $d_X^(n + 1) compose d_X^n = 0$). The *homotopy category* $K(cal(A))$ has the same objects as $"Ch"(cal(A))$, with morphisms modulo cochain homotopy ($f tilde g$ if there exist $h^n : X^n -> Y^(n - 1)$ with $f^n - g^n = d_Y^(n - 1) compose h^n + h^(n + 1) compose d_X^n$).
  + The *shift* $X[1]$ has $(X[1])^n := X^(n + 1)$ and $d_(X[1])^n := -d_X^(n + 1)$.
  + For any cochain map $f : X^bullet -> Y^bullet$, its *mapping cone* $op("Cone")(f)$ is the complex with $op("Cone")(f)^n := X^(n + 1) plus.o Y^n$ and differential
    $
      d_(op("Cone")(f))^n := mat(-d_X^(n + 1), 0; f^(n + 1), d_Y^n),
    $
    which squares to zero because $d_Y^(n + 1) compose f^(n + 1) - f^(n + 2) compose d_X^(n + 1) = 0$. The canonical inclusion $i : Y -> op("Cone")(f)$, $y |-> (0, y)$, and projection $p : op("Cone")(f) -> X[1]$, $(x, y) |-> x$, are cochain maps forming the *standard triangle* $X ->^f Y ->^i op("Cone")(f) ->^p X[1]$.
  Declaring a triangle in $K(cal(A))$ to be distinguished if it is isomorphic in $K(cal(A))$ to a standard triangle equips $K(cal(A))$ with a triangulated structure.
] <p2-dih-def-mapping-cone>

A morphism $s : X^bullet -> Y^bullet$ in $"Ch"(cal(A))$ (or $K(cal(A))$) is a *quasi-isomorphism* if $H^n(s) : H^n(X) -> H^n(Y)$ is an isomorphism for all $n in ZZ$. Because $0 -> Y ->^i op("Cone")(s) ->^p X[1] -> 0$ is a degreewise split short exact sequence in $"Ch"(cal(A))$ whose connecting homomorphisms $delta^(n - 1) : H^(n - 1)(X[1]) = H^n(X) -> H^n(Y)$ equal $H^n(s)$, the morphism $s$ is a quasi-isomorphism if and only if $op("Cone")(s)$ is *acyclic* ($H^n(op("Cone")(s)) = 0$ for all $n$). To invert the class $S$ of quasi-isomorphisms without destroying the triangulated structure, Verdier introduced the calculus of fractions in $K(cal(A))$.

#theorem("Verdier localization and the derived category D(A)")[
  Let $S$ be the class of quasi-isomorphisms in $K(cal(A))$. Then $S$ is a *multiplicative system* compatible with triangulation: $S$ contains all identities, is closed under composition and shifts, satisfies the *Ore conditions* (every cospan $X ->^f Y <-^s Y'$ with $s in S$ completes to a commutative square $s compose g = f compose t$ in $K(cal(A))$ with $t : X' -> X$ in $S$, and dually for spans), and satisfies equalization ($s compose f = 0$ with $s in S$ implies $f compose t = 0$ for some $t in S$, and dually).

  Consequently, the *derived category* $D(cal(A)) := K(cal(A))[S^(-1)]$ has objects $"Ob"(K(cal(A)))$ and morphisms $X -> Y$ represented by equivalence classes of *left roofs* (fractions) $X <-^s X' ->^f Y$ with $s in S$, where two roofs $X <-^(s_1) X_1 ->^(f_1) Y$ and $X <-^(s_2) X_2 ->^(f_2) Y$ are equivalent if there is a third roof $X <-^(s_3) X_3 ->^(f_3) Y$ dominating both in $K(cal(A))$. Moreover, $D(cal(A))$ carries a unique triangulated structure making the localization functor $Q : K(cal(A)) -> D(cal(A))$ triangulated, and $H^0 : D(cal(A)) -> cal(A)$ is a cohomological functor sending every distinguished triangle in $D(cal(A))$ to a long exact sequence in cohomology (modulo standard set-theoretic hypotheses ensuring local smallness: e.g., passing to a larger Grothendieck universe $cal(V)$ in which $cal(A)$ is small, assuming enough K-injectives or K-projectives for $D(cal(A))$, or restricting to bounded-below or bounded-above complexes $D^+(cal(A)), D^-(cal(A))$ when $cal(A)$ has enough injectives or projectives).
] <p2-dih-thm-verdier-localization>

#proof-sketch[
  Closure of $S$ under identities, composition, and shifts is immediate from functoriality of $H^n$. The key step is the Ore condition: given $f : X -> Y$ and $s : Y' -> Y$ in $S$, embed $s$ in a distinguished triangle $Y' ->^s Y ->^u C -> Y'[1]$ in $K(cal(A))$; because $s in S$, the cone $C$ is acyclic. Complete $u compose f : X -> C$ to a distinguished triangle and rotate backward to obtain $X' ->^t X ->^(u compose f) C -> X'[1]$. Since $C$ is acyclic, the cohomology long exact sequence shows $t in S$. By @p2-dih-prop-les (1), $u compose (f compose t) = 0$; by @p2-dih-prop-les (2) applied to $op("Hom")_(K(cal(A)))(X', -)$ on $Y' ->^s Y ->^u C -> Y'[1]$, there exists $g : X' -> Y'$ with $s compose g = f compose t$ in $K(cal(A))$.

  The equalization axiom follows similarly by embedding $s$ in $Y' ->^s Y ->^u C -> Y'[1]$ and factoring $f$ through $C[-1]$. One then defines composition of roofs $(s, f) : X -> Y$ and $(t, g) : Y -> Z$ by applying the Ore condition to $X' ->^f Y <-^t Y'$, and verifies well-definedness, associativity, additivity, and (TR1)--(TR4) by comparing standard triangles in $K(cal(A))$ (see Weibel, Chapter 10, or Gelfand--Manin, Chapter III). Since $H^0 : K(cal(A)) -> cal(A)$ sends every $s in S$ to an isomorphism, it factors through $Q$ to a cohomological functor on $D(cal(A))$, yielding the long exact sequence in cohomology by @p2-dih-prop-les (3).
]

Replacing classical degreewise resolutions by resolutions inside $K(cal(A))$ yields total derived functors defined on *unbounded* complexes.

#definition("K-projective and K-injective complexes and total derived functors")[
  A complex $P in K(cal(A))$ is *K-projective* (Spaltenstein) if $op("Hom")_(K(cal(A)))(P, A) = 0$ for every acyclic complex $A in K(cal(A))$. Dually, $I in K(cal(A))$ is *K-injective* if $op("Hom")_(K(cal(A)))(A, I) = 0$ for every acyclic $A$. Every bounded-above complex of projective objects is K-projective, and every bounded-below complex of injective objects is K-injective.

  Let $F : cal(A) -> cal(B)$ be an additive functor, extended degreewise to $K(cal(A)) -> K(cal(B))$. Its *total right derived functor* is a triangulated functor $R F : D(cal(A)) -> D(cal(B))$ equipped with a natural transformation $t : Q_cal(B) compose F => R F compose Q_cal(A)$ that is universal as the *left* Kan extension (#part-ref(<extE-kan>, [Part II, Extended Note 5])) of $Q_cal(B) compose F$ along $Q_cal(A)$: for every functor $G : D(cal(A)) -> D(cal(B))$, composition with $t$ gives a bijection $op("Nat")(R F, G) tilde.equiv op("Nat")(Q_cal(B) compose F, G compose Q_cal(A))$. Dually, the *total left derived functor* $L F : D(cal(A)) -> D(cal(B))$ is the *right* Kan extension along $Q_cal(A)$, with universal transformation $s : L F compose Q_cal(A) => Q_cal(B) compose F$ (note the standard reversal of "left" and "right" between derived functors and Kan extensions).
] <p2-dih-def-derived-functors>

#proposition("Computing derived Hom and total derived functors via K-resolutions")[
  For any complex $X in K(cal(A))$ and any K-injective complex $I in K(cal(A))$, the localization functor induces an isomorphism
  $
    op("Hom")_(K(cal(A)))(X, I) tilde.equiv op("Hom")_(D(cal(A)))(X, I),
  $
  and dually $op("Hom")_(K(cal(A)))(P, Y) tilde.equiv op("Hom")_(D(cal(A)))(P, Y)$ for every K-projective $P$. If every $X in K(cal(A))$ admits a quasi-isomorphism $i_X : X -> I_X$ with $I_X$ K-injective (for instance, in any Grothendieck abelian category), then $R F$ exists and satisfies $R F(X) tilde.equiv Q_cal(B)(F(I_X))$; dually, K-projective resolutions $p_X : P_X -> X$ compute $L F(X) tilde.equiv Q_cal(B)(F(P_X))$. Moreover, if $cal(A)$ has enough injectives (e.g., any Grothendieck abelian category) and $M, N in cal(A)$ are concentrated in degree $0$, then classical injective resolutions are K-injective, giving $op("Ext")^n_cal(A)(M, N) tilde.equiv op("Hom")_(D(cal(A)))(M, N[n])$ and (for left exact $F$) $H^n(R F(M)) tilde.equiv R^n F(M)$ (#part-ref(<co4-u3-sec-ext-tor>, [Part V, Chapter 5])).
] <p2-dih-prop-kinj-compute>

#proof[
  First observe that for any quasi-isomorphism $s : X' -> X$, embedding $s$ in a distinguished triangle $X' ->^s X -> C -> X'[1]$ with $C$ acyclic and applying the contravariant cohomological functor $op("Hom")_(K(cal(A)))(-, I)$ (@p2-dih-prop-les) produces the exact sequence
  $
    op("Hom")_(K(cal(A)))(C, I) -> op("Hom")_(K(cal(A)))(X, I) ->^(s^*) op("Hom")_(K(cal(A)))(X', I) -> op("Hom")_(K(cal(A)))(C[-1], I).
  $
  Because $C$ and $C[-1]$ are acyclic and $I$ is K-injective, both outer terms vanish, so $s^*$ is an isomorphism. Now any roof $X <-^s X' ->^f I$ in $D(cal(A))$ has a unique morphism $g : X -> I$ in $K(cal(A))$ satisfying $g compose s = f$, so the roof is equivalent to $X <-^(op("id")_X) X ->^g I$. This defines the inverse to $Q : op("Hom")_(K(cal(A)))(X, I) -> op("Hom")_(D(cal(A)))(X, I)$, because any roof equivalence $f compose t = 0$ with $t in S$ forces $g compose (s compose t) = 0$ and hence $g = 0$ by bijectivity of $(s compose t)^*$.

  For existence of $R F$, the isomorphism above makes the full subcategory $K_"inj"(cal(A))$ of K-injective complexes equivalent to $D(cal(A))$ via $Q$, and $I_(-)$ defines a quasi-inverse $D(cal(A)) -> K_"inj"(cal(A))$. Setting $R F(X) := Q_cal(B)(F(I_X))$ with $t_X := Q_cal(B)(F(i_X))$ satisfies the universal property of the left Kan extension: given $alpha : Q_cal(B) compose F => G compose Q_cal(A)$, the unique extension $tilde(alpha)_X : R F(X) -> G(X)$ is $G(Q_cal(A)(i_X))^(-1) compose alpha_(I_X)$. When $cal(A)$ has enough injectives and $M, N$ lie in degree $0$, ordinary injective resolutions $M -> I_M^bullet$ and $N -> I_N^bullet$ are bounded below and hence K-injective, giving $H^n(R F(M)) = H^n(F(I_M^bullet)) = R^n F(M)$ (for left exact $F$) and $op("Hom")_(D(cal(A)))(M, N[n]) tilde.equiv op("Hom")_(K(cal(A)))(M, I_N[n]) = H^n(op("Hom")_cal(A)(M, I_N)) = op("Ext")^n_cal(A)(M, N)$.
]

#remark("Why triangulated categories are an incomplete shadow")[
  Because the morphism $h$ in (TR3) is not unique, the triangulated axioms do not supply functorial choices of mapping cones, and cones need not be functorial in $D(cal(A))$ in general (for instance in $D(ZZ)$, even though special semisimple cases such as $D(k)$ over a field do admit functorial cones); likewise, $D(cal(A))$ cannot reconstruct homotopy limits or colimits of general diagrams from its $1$-categorical structure alone. Retaining the higher chain homotopies that witness commutativity requires lifting from the triangulated homotopy category to a *model category* or an *$(infinity, 1)$-category*.
] <p2-dih-rem-nonfunctorial-cone>

== Quillen Model Categories <p2-dih-sec-model>

Quillen's 1967 axiomatization of *homotopical algebra* isolates the exact lifting and factorization structure shared by topological spaces, simplicial sets, and chain complexes. It guarantees that localization $cal(M)[W^(-1)]$ is locally small, computable via concrete homotopy classes, and functorial under derived adjunctions.

#definition("Quillen model category")[
  A *Quillen model category* is a category $cal(M)$ equipped with three distinguished classes of morphisms --- *weak equivalences* $W$, *fibrations* $F$, and *cofibrations* $C$ --- satisfying five axioms (where morphisms in $W inter F$ are *acyclic fibrations* and those in $W inter C$ are *acyclic cofibrations*):
  + *(MC1) Bicompleteness:* $cal(M)$ possesses all small limits and colimits (#part-ref(<co2-unit-limits>, [Part II, Chapter 4])), in particular an initial object $emptyset$ and a terminal object $*$.
  + *(MC2) 2-out-of-3:* For composable morphisms $f, g$, if any two of $f, g, g compose f$ belong to $W$, then so does the third.
  + *(MC3) Retracts:* Each of $W$, $F$, and $C$ is closed under retracts in the arrow category $op("Fun")([1], cal(M))$.
  + *(MC4) Lifting:* Given any commutative square $p compose u = v compose i$ with $i : A -> B$ and $p : X -> Y$, a diagonal lift $h : B -> X$ satisfying $h compose i = u$ and $p compose h = v$ exists whenever either ($i in C inter W$ and $p in F$) or ($i in C$ and $p in F inter W$).
  + *(MC5) Functorial factorization:* Every morphism $f : X -> Y$ factors functorially in two ways: $f = p compose i$ with $i in C$, $p in F inter W$, and $f = q compose j$ with $j in C inter W$, $q in F$ (following Hovey's modern strengthening of Quillen's original non-functorial factorization axiom).
  An object $X in cal(M)$ is *cofibrant* if $emptyset -> X$ lies in $C$, and *fibrant* if $X -> *$ lies in $F$. Applying (MC5) to $emptyset -> X$ and $X -> *$ produces functorial *cofibrant replacement* $Q X ->^(q_X) X$ ($Q X$ cofibrant, $q_X in F inter W$) and *fibrant replacement* $X ->^(r_X) R X$ ($R X$ fibrant, $r_X in C inter W$).
] <p2-dih-def-model>

As proved in @p2-dih-exer-retract-arg, axioms (MC3)--(MC5) imply that $C$ is precisely the class of morphisms having the left lifting property against $F inter W$, and $C inter W$ is precisely the class having the left lifting property against $F$ (dually for $F$ and $F inter W$). Consequently, $C$ and $C inter W$ are closed under pushouts and transfinite compositions, while $F$ and $F inter W$ are closed under pullbacks. We now define abstract homotopy internally to $cal(M)$.

#definition("Cylinder objects, path objects, and left/right homotopy")[
  Let $A, X in cal(M)$ and let $f, g : A -> X$ be parallel morphisms.
  + A *cylinder object* for $A$ is a factorization of the fold map $nabla = (op("id")_A, op("id")_A) : A union.sq A ->^(i_0 + i_1) op("Cyl")(A) ->^p A$ with $p in W$. It is *good* if $i_0 + i_1 in C$, and *very good* if also $p in F inter W$ (guaranteed by (MC5)). We say $f$ and $g$ are *left homotopic* ($f tilde_l g$) if $f + g : A union.sq A -> X$ extends along $i_0 + i_1$ to a map $H : op("Cyl")(A) -> X$ for some cylinder object.
  + Dually, a *path object* for $X$ is a factorization of the diagonal $Delta = (op("id")_X, op("id")_X) : X ->^r op("Path")(X) ->^((p_0, p_1)) X times X$ with $r in W$ (*good* if $(p_0, p_1) in F$, *very good* if also $r in C inter W$). We say $f$ and $g$ are *right homotopic* ($f tilde_r g$) if $(f, g) : A -> X times X$ lifts along $(p_0, p_1)$ to $K : A -> op("Path")(X)$ for some path object.
] <p2-dih-def-homotopy>

#lemma("Coincidence of left and right homotopy on cofibrant\u{2013}fibrant pairs")[
  If $A in cal(M)$ is cofibrant and $X in cal(M)$ is fibrant, then $tilde_l$ and $tilde_r$ coincide on $op("Hom")_cal(M)(A, X)$, are independent of the choice of good cylinder or good path object, and define an equivalence relation $tilde$ compatible with composition on cofibrant--fibrant objects.
] <p2-dih-lem-homotopy-equiv>

#proof[
  Reflexivity ($f compose p$) and symmetry (swapping $i_0, i_1$) are immediate. First observe that any left homotopy $H : op("Cyl")_0(A) -> X$ on an arbitrary cylinder $A union.sq A ->^(j_0 + j_1) op("Cyl")_0(A) ->^q A$ ($q in W$) can be replaced by a good one: factor $j_0 + j_1 = a compose (i_0 + i_1)$ by (MC5) with $i_0 + i_1 : A union.sq A -> op("Cyl")(A)$ in $C$ and $a in F inter W$, so $p := q compose a in W$ by (MC2) and $H compose a$ is a left homotopy on the good cylinder $op("Cyl")(A)$; dually, factoring $(q_0, q_1)$ into $C inter W$ followed by $F$ replaces any right homotopy by one on a good path object. Now suppose $f tilde_l g$ via a good cylinder $A union.sq A ->^(i_0 + i_1) op("Cyl")(A) ->^p A$. Because $emptyset -> A$ lies in $C$, its pushout along $emptyset -> A$ shows the coproduct inclusion $op("in")_0 : A -> A union.sq A$ lies in $C$, so $i_0 = (i_0 + i_1) compose op("in")_0 in C$. Since $p compose i_0 = op("id")_A in W$ and $p in W$, (MC2) gives $i_0 in C inter W$. Now let $X ->^r op("Path")(X) ->^((p_0, p_1)) X times X$ be *any* good path object. The square with left vertical $i_0 : A -> op("Cyl")(A)$ (in $C inter W$), right vertical $(p_0, p_1) : op("Path")(X) -> X times X$ (in $F$), top map $r compose f : A -> op("Path")(X)$, and bottom map $(f compose p, H) : op("Cyl")(A) -> X times X$ commutes because $(p_0, p_1) compose r compose f = (f, f) = (f compose p compose i_0, H compose i_0)$. By (MC4), a lift $Phi : op("Cyl")(A) -> op("Path")(X)$ exists, and $K := Phi compose i_1 : A -> op("Path")(X)$ satisfies $(p_0, p_1) compose K = (f, g)$, proving $f tilde_r g$ for every good path object.

  Dually, since $X$ is fibrant, $p_0 : op("Path")(X) -> X$ lies in $F inter W$, so $f tilde_r g$ implies $f tilde_l g$ for every good cylinder object. For transitivity, if $H : op("Cyl")(A) -> X$ witnesses $f tilde_l g$ and $H' : op("Cyl")'(A) -> X$ witnesses $g tilde_l h$ on good cylinders, gluing along $i_1$ and $i'_0$ forms the pushout $C := op("Cyl")(A) union.sq_A op("Cyl")'(A)$. Since $i'_0 in C inter W$, its pushout $op("Cyl")(A) -> C$ lies in $C inter W$, so the induced map $C -> A$ lies in $W$ by (MC2), and $H union.sq_g H' : C -> X$ witnesses $f tilde_l h$. Compatibility with postcomposition ($u compose f tilde_l u compose g$) is immediate from left homotopy, and precomposition ($f compose v tilde_r g compose v$) is immediate from right homotopy.
]

On cofibrant--fibrant objects, the abstract notion of weak equivalence collapses exactly to homotopy equivalence --- the model-categorical generalization of Whitehead's theorem for CW complexes (#part-ref(<co4-xa-sec-whitehead>, [Part V, Extended Note 1])).

#theorem("Whitehead theorem in a Quillen model category")[
  Let $f : A -> B$ be a morphism between cofibrant--fibrant objects in a Quillen model category $cal(M)$. Then $f$ is a weak equivalence if and only if $f$ is a homotopy equivalence, i.e., there exists $g : B -> A$ with $g compose f tilde op("id")_A$ and $f compose g tilde op("id")_B$.
] <p2-dih-thm-whitehead>

#proof[
  ($=>$) Suppose $f in W$. By (MC5), factor $f = p compose i$ with $i : A -> C$ in $C inter W$ and $p : C -> B$ in $F$. By (MC2), $p in F inter W$. Moreover, $C$ is cofibrant ($emptyset -> A ->^i C$ in $C$) and fibrant ($C ->^p B -> *$ in $F$). Since $i in C inter W$ and $A$ is fibrant ($A -> * in F$), (MC4) yields a retraction $r : C -> A$ with $r compose i = op("id")_A$. Choose a good path object $C ->^s op("Path")(C) ->^((p_0, p_1)) C times C$. In the commutative square with left vertical $i : A -> C$ (in $C inter W$), right vertical $(p_0, p_1) : op("Path")(C) -> C times C$ (in $F$), top map $s compose i$, and bottom map $(i compose r, op("id")_C)$, (MC4) supplies a lift $K : C -> op("Path")(C)$ witnessing $i compose r tilde_r op("id")_C$. Dually, since $B$ is cofibrant and $p in F inter W$, (MC4) yields a section $t : B -> C$ with $p compose t = op("id")_B$. Choosing a good cylinder $C union.sq C ->^(i_0 + i_1) op("Cyl")(C) ->^q C$, the square with left vertical $i_0 + i_1$ (in $C$), right vertical $p$ (in $F inter W$), top map $(t compose p) + op("id")_C$, and bottom map $p compose q$ commutes because $p compose ((t compose p) + op("id")_C) = p + p = p compose q compose (i_0 + i_1)$; hence (MC4) supplies a lift $H : op("Cyl")(C) -> C$ witnessing $t compose p tilde_l op("id")_C$. Setting $g := r compose t : B -> A$ and applying @p2-dih-lem-homotopy-equiv gives $g compose f = r compose t compose p compose i tilde r compose op("id")_C compose i = op("id")_A$ and $f compose g = p compose i compose r compose t tilde p compose op("id")_C compose t = op("id")_B$.

  ($<=$) Conversely, let $f : A -> B$ have homotopy inverse $g : B -> A$ between cofibrant--fibrant objects. Factor $f = p compose i$ with $i : A -> C$ in $C inter W$ and $p : C -> B$ in $F$; again $C$ is cofibrant--fibrant, and by the ($=>$) direction applied to $i in C inter W$, $i$ is a homotopy equivalence. Hence $p$ is a homotopy equivalence with homotopy inverse $s : B -> C$, and it suffices by (MC2) to prove $p in W$. Let $H : op("Cyl")(B) -> B$ be a good left homotopy from $p compose s$ to $op("id")_B$. As in the proof of @p2-dih-lem-homotopy-equiv, $B$ cofibrant implies $j_0 : B -> op("Cyl")(B)$ lies in $C inter W$. Lifting $H$ against $p in F$ along $j_0$ with top map $s$ yields $tilde(H) : op("Cyl")(B) -> C$ with $tilde(H) compose j_0 = s$ and $p compose tilde(H) = H$. Put $s' := tilde(H) compose j_1 : B -> C$; then $p compose s' = op("id")_B$ and $s' tilde_l s$, so $s' compose p tilde_l op("id")_C$.

  Now factor $s' = b compose a$ with $a : B -> E$ in $C inter W$ and $b : E -> C$ in $F$. Since $(p compose b) compose a = p compose s' = op("id")_B in W$ and $a in W$, (MC2) gives $p compose b in W$. Because $b compose (a compose p) = s' compose p tilde_l op("id")_C$, take a good left homotopy $L : op("Cyl")(C) -> C$ from $b compose (a compose p)$ to $op("id")_C$. Since $C$ is cofibrant, $k_0 : C -> op("Cyl")(C)$ lies in $C inter W$, so (MC4) lifts $L$ against $b in F$ along $k_0$ with top map $a compose p$ to a map $tilde(L) : op("Cyl")(C) -> E$. Setting $sigma := tilde(L) compose k_1 : C -> E$ yields $b compose sigma = op("id")_C$. Therefore $p : C -> B$ is a retract of $p compose b : E -> B$ in the arrow category via $(sigma, op("id")_B)$ and $(b, op("id")_B)$, since $b compose sigma = op("id")_C$ and $(p compose b) compose sigma = p$. By (MC3), $p compose b in W$ forces $p in W$, and hence $f = p compose i in W$ by (MC2).
]

#theorem("Homotopy category of a model category")[
  For any Quillen model category $cal(M)$, define its *homotopy category* $op("Ho")(cal(M))$ to have the same objects as $cal(M)$ and morphism sets
  $
    op("Hom")_(op("Ho")(cal(M)))(X, Y) := op("Hom")_cal(M)(Q R X, Q R Y) slash tilde quad (tilde.equiv op("Hom")_cal(M)(Q X, R Y) slash tilde).
  $
  Then the canonical functor $gamma : cal(M) -> op("Ho")(cal(M))$ sending $f$ to $[Q R f]$ exhibits $op("Ho")(cal(M))$ as the localization $cal(M)[W^(-1)]$: every functor $F : cal(M) -> cal(D)$ carrying $W$ into isomorphisms factors uniquely through $gamma$. Moreover, $gamma(f)$ is an isomorphism in $op("Ho")(cal(M))$ if and only if $f in W$.
] <p2-dih-thm-homotopy-cat>

#proof-sketch[
  Functoriality of $Q$ and $R$ together with @p2-dih-lem-homotopy-equiv ensures that $op("Ho")(cal(M))$ is a well-defined locally small category. For $w : X -> Y$ in $W$, (MC2) implies $Q R w : Q R X -> Q R Y$ lies in $W$ between cofibrant--fibrant objects, so @p2-dih-thm-whitehead makes $gamma(w)$ an isomorphism. Conversely, if $gamma(f)$ is an isomorphism, $Q R f$ is a homotopy equivalence between cofibrant--fibrant objects, hence $Q R f in W$ by @p2-dih-thm-whitehead and $f in W$ by (MC2). For the universal property, any $F : cal(M) -> cal(D)$ inverting $W$ identifies left homotopic maps (since $F(p) compose F(i_0) = F(p) compose F(i_1) = op("id")_(F(A))$ forces $F(i_0) = F(i_1)$), so $overline(F)(X) := F(X)$ with action on $[u] : Q R X -> Q R Y$ via $F(r_Y)^(-1) compose F(q_(R Y)) compose F(u) compose F(q_(R X))^(-1) compose F(r_X)$ gives the unique factorization (Hovey, Theorem 1.2.10).
]

Model categories also turn adjunctions (#part-ref(<co2-def-adjunction>, [Part II, Chapter 5])) directly into derived adjunctions via the following six-line lemma.

#lemma("Ken Brown's lemma")[
  Let $F : cal(M) -> cal(N)$ be a functor between model categories that maps every acyclic cofibration between cofibrant objects to a weak equivalence in $cal(N)$. Then $F$ maps every weak equivalence between cofibrant objects to a weak equivalence in $cal(N)$.
] <p2-dih-lem-ken-brown>

#proof[
  Let $f : A -> B$ be in $W_cal(M)$ with $A, B$ cofibrant. Factor $(f, op("id")_B) : A union.sq B ->^q C ->^p B$ with $q in C_cal(M)$ and $p in F_cal(M) inter W_cal(M)$. Because $A$ and $B$ are cofibrant, both coproduct inclusions $i_A : A -> A union.sq B$ and $i_B : B -> A union.sq B$ lie in $C_cal(M)$, so $q compose i_A$ and $q compose i_B$ are cofibrations with cofibrant target $C$. Since $p compose (q compose i_A) = f in W_cal(M)$ and $p compose (q compose i_B) = op("id")_B in W_cal(M)$, (MC2) shows $q compose i_A, q compose i_B in C_cal(M) inter W_cal(M)$. By hypothesis, $F(q compose i_A)$ and $F(q compose i_B)$ lie in $W_cal(N)$. From $F(p) compose F(q compose i_B) = op("id")_(F(B)) in W_cal(N)$, (MC2) yields $F(p) in W_cal(N)$, and hence $F(f) = F(p) compose F(q compose i_A) in W_cal(N)$.
]

#definition("Quillen adjunction and Quillen equivalence")[
  An adjunction $F : cal(M) arrow.r.l cal(N) : G$ between model categories is a *Quillen adjunction* if $F$ preserves cofibrations and acyclic cofibrations (equivalently, by adjointness of lifting properties, $G$ preserves fibrations and acyclic fibrations). By @p2-dih-lem-ken-brown, $F compose Q_cal(M)$ and $G compose R_cal(N)$ preserve all weak equivalences and therefore descend to *total derived functors* forming a derived adjunction
  $
    L F : op("Ho")(cal(M)) arrow.r.l op("Ho")(cal(N)) : R G.
  $
  A Quillen adjunction $(F, G)$ is a *Quillen equivalence* if for every cofibrant $X in cal(M)$ and fibrant $Y in cal(N)$, a morphism $f : F X -> Y$ lies in $W_cal(N)$ if and only if its adjunct $tilde(f) : X -> G Y$ lies in $W_cal(M)$ (equivalently, $(L F, R G)$ is an adjoint equivalence of homotopy categories).
] <p2-dih-def-quillen-adj>

#example("Three canonical Quillen model structures")[
  The three founding examples of model categories organize classical homotopy theory and homological algebra under one roof:
  #data-table(
    columns: (0.95fr, 1.4fr, 1.3fr, 1.35fr),
    header: ([Model category], [Weak equivalences $W$], [Fibrations $F$], [Cofibrations $C$]),
    (
      ([$"Top"$ (Quillen)], [Weak homotopy equivalences ($pi_n$-isomorphisms for all $n >= 0$)], [Serre fibrations (RLP vs. $D^n times {0} arrow.r.hook D^n times [0, 1]$); all spaces fibrant], [Retracts of relative cell complexes; CW complexes cofibrant]),
      ([$"sSet"$ (Kan--Quillen)], [Maps $f$ whose realization $|f|$ is in $W_"Top"$], [Kan fibrations (RLP vs. $Lambda^n_k arrow.r.hook Delta^n$, $n >= 1$, $0 <= k <= n$); Kan complexes fibrant], [Levelwise monomorphisms; all simplicial sets cofibrant]),
      ([$"Ch"_+(R)$ (projective)], [Quasi-isomorphisms ($H_n$-isomorphisms for all $n >= 0$)], [Surjections in degrees $n >= 1$; all complexes fibrant], [Degreewise split monomorphisms with degreewise projective cokernels; complexes of projectives cofibrant]),
    ),
  )
  The geometric realization and singular complex adjunction $|-| : "sSet" arrow.r.l "Top" : op("Sing")$ is a *Quillen equivalence* (Milnor--Quillen), showing that combinatorial simplicial sets model the full homotopy theory of spaces. Extending the projective model structure to unbounded complexes $"Ch"(R)$ produces a model category whose cofibrant objects are the *dg-projective* complexes (degreewise projective and K-projective) and whose homotopy category is $D(R)$.
] <p2-dih-ex-models>

== Quasicategories and $(infinity, 1)$-Categories <p2-dih-sec-infinity>

Model categories compute derived functors and homotopy limits, yet passing to $op("Ho")(cal(M))$ still discards higher homotopies, and model structures themselves are not invariant under equivalence of homotopy theories (a single homotopy theory admits many incompatible model presentations). An *$(infinity, 1)$-category* keeps $k$-morphisms for every $k >= 1$, with all $k$-morphisms invertible for $k >= 2$. Among equivalent models (complete Segal spaces, Segal categories, simplicially enriched categories), Boardman--Vogt's *weak Kan complexes* --- developed into a complete categorical calculus by Joyal and Lurie under the name *quasicategories* --- provide the sharpest combinatorial model.

#definition("Simplicial sets, horns, Kan complexes, and quasicategories")[
  Let $Delta$ be the *simplex category* of nonempty finite linear orders $[n] = {0 < 1 < dots < n}$ and order-preserving maps, generated by coface maps $d^i : [n - 1] -> [n]$ (missing $i$) and codegeneracy maps $s^i : [n + 1] -> [n]$ (repeating $i$). A *simplicial set* is a presheaf $X : Delta^("op") -> "Set"$, with face maps $d_i : X_n -> X_(n - 1)$ and degeneracy maps $s_i : X_n -> X_(n + 1)$. Let $Delta^n := op("Hom")_Delta(-, [n])$ be the standard $n$-simplex, $partial Delta^n subset.eq Delta^n$ its boundary (union of all $(n - 1)$-faces), and for $n >= 1$ and $0 <= k <= n$, let the *$k$-th horn* $Lambda^n_k subset.eq Delta^n$ be the union of all $(n - 1)$-faces except the $k$-th face $d^k(Delta^(n - 1))$ opposite vertex $k$.
  + A simplicial set $X$ is a *Kan complex* (an *$infinity$-groupoid*) if every horn map $Lambda^n_k -> X$ ($0 <= k <= n$, $n >= 1$) extends to an $n$-simplex $Delta^n -> X$.
  + A simplicial set $cal(C)$ is a *quasicategory* (or *$(infinity, 1)$-category*) if every *inner horn* $Lambda^n_k -> cal(C)$ ($0 < k < n$, $n >= 2$) extends to $Delta^n -> cal(C)$.
] <p2-dih-def-sset-horns>

Inner horn filling for $Lambda^2_1 -> cal(C)$ asserts that every composable pair of $1$-simplices $x ->^f y ->^g z$ admits a $2$-simplex witnessing a composite $h : x -> z$, while higher inner horns witness associativity and all higher coherences. Outer horns $Lambda^2_0$ and $Lambda^2_2$ invert $1$-morphisms; thus Kan complexes are precisely quasicategories whose $1$-morphisms are all invertible up to homotopy. For any ordinary category $cal(A)$, its *nerve* $N(cal(A))_n := op("Fun")([n], cal(A))$ is a quasicategory with *unique* inner horn fillers (@p2-dih-exer-nerve-horn). More generally, the *homotopy coherent nerve* $N_"hc"(cal(M)^"cf")$ of the simplicially enriched subcategory of cofibrant--fibrant objects in any simplicial model category is a quasicategory, producing the $infinity$-category of spaces $cal(S) := N_"hc"("Kan")$ and the $infinity$-category $op("Cat")_infinity$ of small $infinity$-categories.

#proposition("The homotopy category h(C) of a quasicategory")[
  Let $cal(C)$ be a quasicategory. Call two $1$-simplices $f, g : x -> y$ ($d_1 f = d_1 g = x$, $d_0 f = d_0 g = y$) *homotopic* ($f tilde g$) if there exists a $2$-simplex $sigma in cal(C)_2$ with $(d_0 sigma, d_1 sigma, d_2 sigma) = (s_0(y), g, f)$. Then $tilde$ is an equivalence relation on parallel $1$-simplices, and defining $[g] compose [f] := [d_1(tau)]$ for any $2$-simplex $tau$ filling the inner horn $(g, -, f) : Lambda^2_1 -> cal(C)$ yields a well-defined $1$-category $h(cal(C))$ with objects $cal(C)_0$ and identity morphisms $[s_0(x)]$.
] <p2-dih-prop-ho-cat>

#proof[
  For reflexivity, the degenerate $2$-simplex $s_1(f)$ satisfies $d_0 s_1(f) = s_0 d_0(f) = s_0(y)$ and $d_1 s_1(f) = d_2 s_1(f) = f$, so $f tilde f$. Suppose $f tilde g$ via $sigma_3$ (with edges $01 = f$, $02 = g$, $12 = s_0(y)$) and $f tilde h$ via $sigma_2$ (edges $01 = f$, $03 = h$, $13 = s_0(y)$). Together with the degenerate $2$-simplex $sigma_0 := s_0(s_0(y))$ on $(1, 2, 3)$, the triple $(sigma_0, -, sigma_2, sigma_3)$ defines an inner horn $Lambda^3_1 -> cal(C)$. Its filler $Theta : Delta^3 -> cal(C)$ has missing face $d_1(Theta)$ on $(0, 2, 3)$ with edges $(d_0, d_1, d_2) = (s_0(y), h, g)$, proving $g tilde h$. Taking $h = f$ gives symmetry, and combining symmetry with this implication gives transitivity.

  To verify that composition is independent of the choice of filler, suppose $tau_3$ (on $(0, 1, 2)$) and $tau_2$ (on $(0, 1, 3)$) both witness composites $h$ and $h'$ of $f : x -> y$ and $g : y -> z$. Putting $tau_0 := s_1(g)$ on $(1, 2, 3)$ defines an inner horn $(tau_0, -, tau_2, tau_3) : Lambda^3_1 -> cal(C)$ whose filler $Theta$ has face $d_1(Theta)$ witnessing $h tilde h'$. Independence of representatives follows from two $Lambda^3_2$ fillers: if $g tilde g'$ via $sigma_0$ on $(1, 2, 3)$ and $tau_3$ witnesses $h$ as a composite of $(f, g)$, filling $(sigma_0, s_1(h), -, tau_3) : Lambda^3_2 -> cal(C)$ yields a face $d_2(Theta)$ showing $h$ is also a composite of $(f, g')$; similarly, if $f tilde f'$ via $sigma_3$ on $(0, 1, 2)$ and $tau_1$ witnesses $h$ as a composite of $(f', g)$, filling $(s_0(g), tau_1, -, sigma_3) : Lambda^3_2 -> cal(C)$ yields $d_2(Theta)$ showing $h$ is also a composite of $(f, g)$.

  For associativity of $x ->^f y ->^g z ->^k w$, choose $2$-simplices $sigma_3$ witnessing $u$ as $g compose f$, $sigma_0$ witnessing $v$ as $k compose g$, and $sigma_1$ witnessing $r$ as $k compose u$. The inner horn $(sigma_0, sigma_1, -, sigma_3) : Lambda^3_2 -> cal(C)$ fills to $Theta$, whose face $d_2(Theta)$ on $(0, 1, 3)$ has edges $(v, r, f)$, so $[k] compose ([g] compose [f]) = [r] = ([k] compose [g]) compose [f]$. Finally, $s_0(f)$ has boundary $(f, f, s_0(x))$ and $s_1(f)$ has boundary $(s_0(y), f, f)$, giving $[f] compose [s_0(x)] = [f] = [s_0(y)] compose [f]$.
]

To go beyond $h(cal(C))$, we extract the full homotopy type of morphisms between two objects and lift universal properties (#part-ref(<co2-unit-yoneda>, [Part II, Chapter 3])) to contractible spaces of cones.

#definition("Mapping spaces, slice quasicategories, and infinity-limits")[
  Let $cal(C)$ be a quasicategory and $x, y in cal(C)_0$.
  + The *(right-pinched) mapping space* $op("Map")_cal(C)(x, y)$ is the simplicial set whose $n$-simplices are maps $sigma : Delta^(n + 1) -> cal(C)$ whose restriction to the face $Delta^({0, dots, n})$ is the constant $n$-simplex at $x$ and whose final vertex $n + 1$ maps to $y$. By Joyal's theorem, $op("Map")_cal(C)(x, y)$ is always a Kan complex, with $pi_0(op("Map")_cal(C)(x, y)) tilde.equiv op("Hom")_(h(cal(C)))(x, y)$.
  + For simplicial sets $K, L$, their *join* $K star L$ has $(K star L)_n := K_n union.sq L_n union.sq union.sq.big_(i + j = n - 1) K_i times L_j$ (extending $[i] star [j] = [i + j + 1]$). Given a diagram $p : K -> cal(C)$, the *overcategory* (or *slice quasicategory*) $cal(C)_(slash p)$ is characterized by $op("Hom")_"sSet"(L, cal(C)_(slash p)) tilde.equiv op("Hom")_p(L star K, cal(C))$ (maps extending $p$ on $K$), and dually the *undercategory* $cal(C)_(p slash)$ via $K star L -> cal(C)$.
  + An object $z in cal(D)_0$ of a quasicategory $cal(D)$ is *terminal* if $op("Map")_cal(D)(w, z)$ is a contractible Kan complex for every $w in cal(D)_0$ (equivalently, every map $partial Delta^n -> cal(D)$ sending vertex $n$ to $z$ extends to $Delta^n -> cal(D)$ for $n >= 1$). A *limit* of $p : K -> cal(C)$ is a terminal object of $cal(C)_(slash p)$ (a cone $Delta^0 star K -> cal(C)$), and a *colimit* is an initial object of $cal(C)_(p slash)$ (a cocone $K star Delta^0 -> cal(C)$).
] <p2-dih-def-mapping-space>

Because terminal objects in a quasicategory form a contractible Kan complex (when nonempty), $infinity$-limits and $infinity$-colimits are unique up to *contractible choice*, and inside $N_"hc"(cal(M)^"cf")$ they compute homotopy limits and colimits --- making mapping cones (pushouts along $X -> 0$) strictly functorial in the derived $infinity$-category $cal(D)(cal(A))$.

Specifying a functor $S^("op") -> op("Cat")_infinity$ directly requires an infinite tower of coherent homotopy commutativity data. Lurie's *Straightening--Unstraightening* theorem generalizes Grothendieck's category-of-elements correspondence (#part-ref(<extA-sec-elements>, [Part II, Extended Note 1])) to replace coherent functors by a purely lifting-theoretic notion of fibration.

#definition("Cartesian fibrations of quasicategories")[
  A map $p : cal(E) -> cal(B)$ of simplicial sets is an *inner fibration* if it has the right lifting property against all inner horns $Lambda^n_k arrow.r.hook Delta^n$ ($0 < k < n$). An edge $f : x -> y$ in $cal(E)$ is *$p$-Cartesian* if for every $n >= 2$, every lifting problem
  $
    Lambda^n_n ->^u cal(E), quad Delta^n ->^v cal(B) quad "with" p compose u = v|_(Lambda^n_n) "and" u|_(Delta^({n - 1, n})) = f
  $
  admits a filler $Delta^n -> cal(E)$ (equivalently, when $cal(E)$ and $cal(B)$ are quasicategories, for every $z in cal(E)_0$ the induced postcomposition square relating $op("Map")_cal(E)(z, x)$, $op("Map")_cal(E)(z, y)$, $op("Map")_cal(B)(p z, p x)$, and $op("Map")_cal(B)(p z, p y)$ is a homotopy pullback of Kan complexes). An inner fibration $p : cal(E) -> cal(B)$ is a *Cartesian fibration* if for every $y in cal(E)_0$ and every edge $e : b -> p(y)$ in $cal(B)$, there exists a $p$-Cartesian edge $f : x -> y$ lifting $e$. (Dually, *coCartesian fibrations* lift edges forward via $Lambda^n_0$; when all fibers are Kan complexes, Cartesian fibrations are called *right fibrations*.)
] <p2-dih-def-cartesian-fib>

#theorem("Lurie's Straightening\u{2013}Unstraightening equivalence")[
  For every simplicial set $S$, there is an equivalence of $infinity$-categories
  $
    op("Cart")(S) tilde.equiv op("Fun")(S^("op"), op("Cat")_infinity)
  $
  between the $infinity$-category of Cartesian fibrations over $S$ (with morphisms preserving Cartesian edges) and the $infinity$-category of contravariant functors from $S$ to $op("Cat")_infinity$, sending a Cartesian fibration $p : cal(E) -> S$ to the functor $s |-> cal(E)_s := p^(-1)(s)$ with transition functors induced by $p$-Cartesian lifts. Dually, $op("coCart")(S) tilde.equiv op("Fun")(S, op("Cat")_infinity)$, and restricting to right fibrations yields the $infinity$-categorical Grothendieck construction $op("RFib")(S) tilde.equiv op("Fun")(S^("op"), cal(S))$.
] <p2-dih-thm-straightening>

#proof-sketch[
  This is a foundational theorem of Lurie (*Higher Topos Theory*, Theorem 3.2.0.1). One equips the slice category $"sSet"^+_(slash S^sharp)$ of marked simplicial sets over $S^sharp$ (with all edges of $S$ marked) with the *Cartesian model structure*, whose fibrant objects are Cartesian fibrations $p : cal(E) -> S$ marked by precisely their $p$-Cartesian edges, and constructs a Quillen adjunction $(op("St")^+_S, op("Un")^+_S)$ between $"sSet"^+_(slash S^sharp)$ and simplicially enriched functors $frak(C)[S]^("op") -> "sSet"^+$ equipped with the projective model structure induced by the Cartesian (marked) model structure on $"sSet"^+ = "sSet"^+_(slash Delta^0)$ (whose fibrant objects are quasicategories with equivalences marked). The unstraightening functor generalizes the relative nerve of a simplicial functor. Following HTT Section 3.2.4, one establishes the Quillen equivalence on $S = Delta^0$ and simplices $S = Delta^n$ via explicit mapping-space comparisons, and reduces general $S$ by base-change and skeletal gluing over simplices.
]

#remark("Extended TQFTs and the Cobordism Hypothesis")[
  In #part-ref(<p2-note-monoidal-tqft>, [Part II, Extended Note 7]) (#part-ref(<p2-mt-sec-tqft>, [Atiyah--Segal TQFT])), a $d$-dimensional TQFT is a symmetric monoidal functor $"Cob"_d -> "Vect"_k$ assigning vector spaces to closed $(d - 1)$-manifolds and linear maps to $d$-bordisms. Locality in quantum field theory demands cutting manifolds all the way down to points, producing the *framed bordism $(infinity, d)$-category* $"Bord"_d^"fr"$ (modeled via $d$-fold complete Segal spaces, iterating the quasicategory formalism), whose $k$-morphisms ($0 <= k <= d$) are collared $k$-dimensional manifolds with corners equipped with $d$-framings (trivializations of $T M plus.o underline(RR)^(d - k)$) and whose $(d + m)$-morphisms ($m >= 1$) are diffeomorphisms and higher isotopies. The *Baez--Dolan--Lurie Cobordism Hypothesis* asserts that for any symmetric monoidal $(infinity, d)$-category $cal(C)$, evaluation at the positively framed point gives an equivalence of $infinity$-groupoids
  $
    op("Fun")^(times.o)("Bord"_d^"fr", cal(C)) tilde.equiv (cal(C)^"fd")^(tilde.equiv),
  $
  where $cal(C)^"fd"$ consists of *fully dualizable* objects (objects admitting duals together with both left and right adjoints recursively for every $k$-morphism at levels $1 <= k < d$, including evaluation, coevaluation, and all units and counits of lower adjunctions). Incorporating a tangential structure $G -> O(d)$ (such as orientations, $G = "SO"(d)$) replaces $(cal(C)^"fd")^(tilde.equiv)$ by homotopy fixed points $((cal(C)^"fd")^(tilde.equiv))^(h G)$ under the induced $O(d)$-action, recovering Calabi--Yau and Frobenius classifications in $d = 2$ and organizing higher-dimensional local field theories.
] <p2-dih-rem-cobordism>

== Homotopy Type Theory and Univalence <p2-dih-sec-hott>

Quasicategories construct $infinity$-groupoids *externally* inside set theory. *Homotopy Type Theory* (HoTT) reverses the perspective: building on Martin-L#("\u{00F6}")f's intensional dependent type theory (#part-ref(<ch07-sec-dependent>, [Part III, Chapter 5]); #part-ref(<adv05>, [Part III, Extended Note 1])), the Awodey--Warren and Voevodsky homotopical interpretation reads types as $infinity$-groupoids (Kan complexes), terms $a : A$ as points, dependent types $P : A -> cal(U)$ as fibrations, and proofs of equality $p : op("Id")_A(a, b)$ as *paths* from $a$ to $b$.

#definition("Martin-L\u{00F6}f identity types and the J-eliminator")[
  In intensional Martin-L#("\u{00F6}")f type theory with universes $cal(U)$:
  + *Formation:* For any type $A : cal(U)$ and terms $x, y : A$, there is an *identity type* $op("Id")_A(x, y) : cal(U)$, written $x =_A y$.
  + *Introduction:* For every $x : A$, there is a canonical term $op("refl")_x : x =_A x$ (the constant path).
  + *Elimination (path induction / $J$-eliminator):* Given a dependent type family $C : Pi_(x, y : A) (x =_A y) -> cal(U)$ and a section $d : Pi_(x : A) C(x, x, op("refl")_x)$, there is a term
    $
      J_(C, d) : Pi_(x, y : A) Pi_(p : x =_A y) C(x, y, p)
    $
    with judgmental computation rule $J_(C, d)(x, x, op("refl")_x) equiv d(x)$.
  From $J$, every family $P : A -> cal(U)$ acquires *transport* $op("transport")^P : (x =_A y) -> P(x) -> P(y)$ (written $p_*$) with $(op("refl")_x)_* equiv op("id")_(P(x))$, and every function $f : A -> B$ acquires an *action on paths* $op("ap")_f : (x =_A y) -> (f(x) =_B f(y))$ with $op("ap")_f(op("refl")_x) equiv op("refl")_(f(x))$.
] <p2-dih-def-id-type>

Geometrically, the $J$-eliminator encodes the homotopy-theoretic fact that the path-space fibration $Sigma_(y : A) (x =_A y) -> A$ has a contractible total space (@p2-dih-exer-hott-contractible). Crucially, $J$ does *not* assume that all proofs of $x =_A y$ are equal; instead, it equips every type with a weak $infinity$-groupoid structure.

#proposition("Groupoid laws for identity types from J")[
  For every type $A : cal(U)$, there exist *path concatenation* $(dot.c) : Pi_(x, y, z : A) (x =_A y) -> (y =_A z) -> (x =_A z)$ and *path inversion* $(-)^(-1) : Pi_(x, y : A) (x =_A y) -> (y =_A x)$ satisfying, for all $p : x =_A y$, $q : y =_A z$, and $r : z =_A w$, the weak groupoid laws up to $2$-paths:
  + $op("refl")_x dot.c p = p$ and $p dot.c op("refl")_y = p$;
  + $p^(-1) dot.c p = op("refl")_y$ and $p dot.c p^(-1) = op("refl")_x$;
  + $(p^(-1))^(-1) = p$;
  + $(p dot.c q) dot.c r = p dot.c (q dot.c r)$.
] <p2-dih-prop-groupoid>

#proof[
  Define concatenation by applying $J$ to $p : x =_A y$ with motive $C_1(x, y, p) := Pi_(z : A) (y =_A z) -> (x =_A z)$ and base case $d_1(x) := lambda z. lambda q. q$; thus $op("refl")_x dot.c q equiv q$ holds judgmentally. Define inversion by applying $J$ to $p : x =_A y$ with motive $C_2(x, y, p) := (y =_A x)$ and base case $d_2(x) := op("refl")_x$; thus $(op("refl")_x)^(-1) equiv op("refl")_x$.

  Now every law follows by a single application of $J$ to $p : x =_A y$:
  + The left unit law $op("refl")_x dot.c p = p$ is witnessed directly by $op("refl")_p$. For the right unit law, apply $J$ with motive $p dot.c op("refl")_y = p$; at $p equiv op("refl")_x$, both sides reduce judgmentally to $op("refl")_x$, witnessed by $op("refl")_(op("refl")_x)$.
  + For $p^(-1) dot.c p = op("refl")_y$ and $p dot.c p^(-1) = op("refl")_x$, apply $J$ to $p$; at $p equiv op("refl")_x$, both reduce judgmentally to $op("refl")_x dot.c op("refl")_x equiv op("refl")_x$, witnessed by $op("refl")_(op("refl")_x)$.
  + For $(p^(-1))^(-1) = p$, apply $J$ to $p$; at $p equiv op("refl")_x$, both sides reduce to $op("refl")_x$.
  + For associativity, apply $J$ to $p$ with motive $Pi_(z, w : A) Pi_(q : y =_A z) Pi_(r : z =_A w) ((p dot.c q) dot.c r = p dot.c (q dot.c r))$. At $p equiv op("refl")_x$, both sides reduce judgmentally to $q dot.c r$, witnessed by $op("refl")_(q dot.c r)$.
]

Types stratify by the dimension above which all higher paths become trivial, recovering proof-irrelevant logic (mere propositions) and constructive sets as the lowest two noncontractible truncation levels.

#definition("Homotopy levels (n-types)")[
  Define the predicate $op("isType")_n(A)$ for integers $n >= -2$ inductively:
  + A type $A$ is *contractible* (a *$(-2)$-type*) if $op("isContr")(A) := Sigma_(a : A) Pi_(x : A) (a =_A x)$ is inhabited.
  + For $n >= -2$, $A$ is an *$(n + 1)$-type* if $op("isType")_(n + 1)(A) := Pi_(x, y : A) op("isType")_n(x =_A y)$ is inhabited.
  In particular, $(-1)$-types are *h-propositions* ($op("isProp")(A)$, equivalent to $Pi_(x, y : A) (x =_A y)$, @p2-dih-exer-hott-contractible), $0$-types are *h-sets* ($op("isSet")(A) := Pi_(x, y : A) Pi_(p, q : x =_A y) (p = q)$, satisfying Uniqueness of Identity Proofs), and $1$-types are *homotopy groupoids*.
] <p2-dih-def-hlevels>

Although general types need not be h-sets, any type whose equality is algorithmically decidable --- including $NN$, $ZZ$, and finite types --- automatically collapses to an h-set.

#theorem("Hedberg's theorem")[
  Every type $A : cal(U)$ with *decidable equality*, meaning $Pi_(x, y : A) ((x =_A y) + not (x =_A y))$ is inhabited (where $not P := P -> bold(0)$), is an h-set.
] <p2-dih-thm-hedberg>

#proof[
  Suppose first that $A$ admits a *weakly constant* family of endomaps $f : Pi_(x, y : A) (x =_A y) -> (x =_A y)$, meaning $f_(x, y)(p) = f_(x, y)(q)$ for all $x, y : A$ and $p, q : x =_A y$. Apply $J$ to $p : x =_A y$ with motive $C(x, y, p) := (f_(x, x)(op("refl")_x) dot.c p = f_(x, y)(p))$. At $p equiv op("refl")_x$, the required equation $f_(x, x)(op("refl")_x) dot.c op("refl")_x = f_(x, x)(op("refl")_x)$ holds by the right unit law (@p2-dih-prop-groupoid). Hence $f_(x, x)(op("refl")_x) dot.c p = f_(x, y)(p)$ for all $p : x =_A y$. Left-concatenating with $(f_(x, x)(op("refl")_x))^(-1)$ and using associativity and the inverse and unit laws yields
  $
    p = (f_(x, x)(op("refl")_x))^(-1) dot.c f_(x, y)(p).
  $
  Since $f_(x, y)(p) = f_(x, y)(q)$ for any $p, q : x =_A y$, it follows immediately that $p = q$, so $A$ is an h-set.

  Now let $d : Pi_(x, y : A) ((x =_A y) + not (x =_A y))$ witness decidable equality. Define $f_(x, y) : (x =_A y) -> (x =_A y)$ by case analysis on $d(x, y)$: if $d(x, y) equiv op("inl")(r)$, put $f_(x, y)(p) := r$; if $d(x, y) equiv op("inr")(nu)$, put $f_(x, y)(p) := op("exfalso")(nu(p))$. In the first branch $f_(x, y)$ is constant, and in the second branch $nu(p) : bold(0)$ implies $f_(x, y)(p) = f_(x, y)(q)$ vacuously. Thus $f$ is weakly constant, and $A$ is an h-set.
]

In ordinary Martin-L#("\u{00F6}")f type theory, nothing specifies the path space $A =_cal(U) B$ of a universe $cal(U)$. Voevodsky's *Univalence Axiom* identifies paths in $cal(U)$ with equivalences of types, formalizing the structuralist principle that equivalent mathematical objects are indiscernible.

#definition("Equivalences and Voevodsky's Univalence Axiom")[
  For a function $f : A -> B$ and $b : B$, define its *homotopy fiber* $op("fib")_f(b) := Sigma_(a : A) (f(a) =_B b)$. We call $f$ an *equivalence*, written $op("isEquiv")(f)$, if $Pi_(b : B) op("isContr")(op("fib")_f(b))$ (an h-proposition assuming function extensionality --- itself implied by Univalence below --- and logically equivalent to $f$ admitting both a left and a right homotopy inverse). Let $(A tilde.equiv B) := Sigma_(f : A -> B) op("isEquiv")(f)$.

  Path induction on $p : A =_cal(U) B$ defines the canonical map $op("idtoeqv")_(A, B) : (A =_cal(U) B) -> (A tilde.equiv B)$ sending $op("refl")_A$ to the identity equivalence $op("id")_A : A tilde.equiv A$. *Voevodsky's Univalence Axiom* asserts that for all $A, B : cal(U)$, the map $op("idtoeqv")_(A, B)$ is itself an equivalence:
  $
    (A =_cal(U) B) tilde.equiv (A tilde.equiv B).
  $
  We write $op("ua") : (A tilde.equiv B) -> (A =_cal(U) B)$ for its inverse. Univalence implies *function extensionality* (pointwise homotopic functions are equal), the *structure identity principle* (isomorphic algebraic or categorical structures are equal), and the *transport computation rule* $op("transport")^(X |-> X)(op("ua")(e), a) = e(a)$.
] <p2-dih-def-univalence>

#proposition("Univalence refutes UIP in a universe")[
  Assuming Voevodsky's Univalence Axiom, the universe $cal(U)$ is not an h-set.
] <p2-dih-prop-not-uip>

#proof[
  Let $"Bool" : cal(U)$ be the two-element type with distinct constructors $op("true"), op("false") : "Bool"$, and let $e : "Bool" tilde.equiv "Bool"$ be Boolean negation ($e(op("true")) = op("false")$, $e(op("false")) = op("true")$). Set $p := op("ua")(e) : "Bool" =_cal(U) "Bool"$. If $cal(U)$ were an h-set, then $p = op("refl")_"Bool"$, so applying $q |-> op("transport")^(X |-> X)(q, op("true"))$ to both sides would yield
  $
    op("false") = e(op("true")) = op("transport")^(X |-> X)(p, op("true")) = op("transport")^(X |-> X)(op("refl")_"Bool", op("true")) = op("true"),
  $
  contradicting $op("false") != op("true")$. Hence $p != op("refl")_"Bool"$ and $cal(U)$ is not an h-set.
]

Combining univalence with *Higher Inductive Types* (types freely generated by both point constructors and path constructors) lets us construct spaces such as spheres, tori, and classifying spaces directly inside type theory and compute their homotopy groups synthetically.

#definition([The circle $S^1$ as a Higher Inductive Type])[
  The *circle* $S^1 : cal(U)$ is the Higher Inductive Type generated by a point constructor $"base" : S^1$ and a path constructor $"loop" : "base" =_(S^1) "base"$. Its *recursion principle* states that for any $B : cal(U)$, $b : B$, and $l : b =_B b$, there exists $f : S^1 -> B$ with $f("base") equiv b$ and $op("ap")_f("loop") = l$. Its *dependent induction principle* states that for any $P : S^1 -> cal(U)$, $b : P("base")$, and dependent path $l : op("transport")^P("loop", b) =_(P("base")) b$, there exists $s : Pi_(x : S^1) P(x)$ with $s("base") equiv b$ and $op("apd")_s("loop") = l$.
] <p2-dih-def-circle>

#theorem("Fundamental group of the circle via encode\u{2013}decode")[
  Assuming Voevodsky's Univalence Axiom, the loop space $Omega(S^1, "base") := ("base" =_(S^1) "base")$ is equivalent to the integers:
  $
    ("base" =_(S^1) "base") tilde.equiv ZZ,
  $
  carrying path concatenation to integer addition. Since $ZZ$ is an h-set by @p2-dih-thm-hedberg, $pi_1(S^1) tilde.equiv ZZ$, and combining this with mere connectedness of $S^1$ shows that $S^1$ is a $1$-type (compare the classical covering-space proof in #part-ref(<co4-u1-sec-circle>, [Part V, Chapter 3])).
] <p2-dih-thm-pi1-s1>

#proof-sketch[
  We present the Licata--Shulman *encode--decode* proof, which internalizes the universal cover $RR -> S^1$ with fiber $ZZ$ into type theory.
  + *Universal cover:* Let $"succ" : ZZ tilde.equiv ZZ$ be the equivalence $n |-> n + 1$. Using $S^1$-recursion into the universe $cal(U)$ and univalence, define the fibration $"Code" : S^1 -> cal(U)$ by
    $
      "Code"("base") := ZZ, quad op("ap")_"Code"("loop") := op("ua")("succ").
    $
    By the transport computation rule for $op("ua")$, $op("transport")^"Code"("loop", n) = n + 1$ and $op("transport")^"Code"("loop"^(-1), n) = n - 1$ for all $n : ZZ$.
  + *Encode:* For every $x : S^1$, define $"encode"_x : ("base" =_(S^1) x) -> "Code"(x)$ by transporting $0 : "Code"("base") equiv ZZ$ along $p$:
    $
      "encode"_x(p) := op("transport")^"Code"(p, 0).
    $
    Intuitively, $"encode"_"base"(p)$ computes the winding number of $p$.
  + *Decode:* Define $"decode"_x : "Code"(x) -> ("base" =_(S^1) x)$ by $S^1$-induction. On $"base"$, set $"decode"_"base"(n) := "loop"^n$ (the $n$-fold concatenation of $"loop"$ for $n >= 0$ and the $(-n)$-fold concatenation of $"loop"^(-1)$ for $n < 0$). Supplying the dependent path over $"loop"$ requires showing that transporting $"decode"_"base"$ across $"loop"$ in the family $x |-> ("Code"(x) -> ("base" =_(S^1) x))$ equals $"decode"_"base"$. Using the standard transport formulas for function types and path spaces (together with function extensionality, implied by univalence), this reduces to checking for every $n : ZZ$ that
    $
      "decode"_"base"(n - 1) dot.c "loop" = "loop"^(n - 1) dot.c "loop" = "loop"^n = "decode"_"base"(n),
    $
    which holds by the groupoid laws of @p2-dih-prop-groupoid.
  + *Equivalence and homomorphism:* First, $"decode"_x("encode"_x(p)) = p$ holds for all $x : S^1$ and $p : "base" =_(S^1) x$ by path induction ($J$) on $p$, reducing at $p equiv op("refl")_"base"$ to $"decode"_"base"(0) equiv op("refl")_"base"$. Second, $"encode"_"base"("decode"_"base"(n)) = n$ follows by integer induction on $n : ZZ$: the base $n = 0$ is $op("transport")^"Code"(op("refl")_"base", 0) equiv 0$, and the steps $n |-> n plus.minus 1$ follow from functoriality of transport, $op("transport")^"Code"(q dot.c "loop"^(plus.minus 1), 0) = op("transport")^"Code"("loop"^(plus.minus 1), op("transport")^"Code"(q, 0)) = n plus.minus 1$. Thus $"encode"_"base"$ and $"decode"_"base"$ are inverse equivalences. Finally, because $"decode"_"base"$ is an equivalence and $"loop"^m dot.c "loop"^n = "loop"^(m + n)$ for all $m, n : ZZ$ (by integer induction and @p2-dih-prop-groupoid), $"decode"_"base"$ carries integer addition to path concatenation, and hence $"encode"_"base"(p dot.c q) = "encode"_"base"(p) + "encode"_"base"(q)$. To conclude that $S^1$ is a $1$-type (not merely that its based loop space is an h-set), observe first that $S^1$ is *merely connected*: $Pi_(x : S^1) ||"base" =_(S^1) x||_(-1)$ holds by $S^1$-induction into h-propositions, sending $"base"$ to $|op("refl")_"base"|_(-1)$ (every path in an h-proposition is automatic). For arbitrary $x, y : S^1$, since $op("isSet")(x =_(S^1) y)$ is an h-proposition (by function extensionality), propositional truncation elimination on $||"base" =_(S^1) x||_(-1)$ and $||"base" =_(S^1) y||_(-1)$ reduces $op("isSet")(x =_(S^1) y)$ to $op("isSet")("base" =_(S^1) "base")$, which holds because $("base" =_(S^1) "base") tilde.equiv ZZ$ is an h-set.
]

#key-idea[
  The four frameworks form a single conceptual staircase for mathematics up to weak equivalence: *derived categories* invert quasi-isomorphisms inside a triangulated $1$-category; *Quillen model categories* supply lifting and factorization axioms that compute $cal(M)[W^(-1)]$ and derived adjunctions; *quasicategories* keep the entire Kan complex of higher homotopies and make homotopy limits, fibrations, and extended TQFTs intrinsic; and *Homotopy Type Theory with Univalence* makes $infinity$-groupoids the native internal language of mathematics, turning spaces into types and universal covers into fibrations over $cal(U)$.
] <p2-dih-key-unification>

#reference-note[
  Triangulated and derived categories follow Weibel, *An Introduction to Homological Algebra* (Cambridge, 1994, Chapter 10), Gelfand--Manin, *Methods of Homological Algebra* (Springer, 2003), and Spaltenstein, *Resolutions of Unbounded Complexes* (*Compositio Math.*, 1988). Quillen model categories follow Quillen, *Homotopical Algebra* (Springer LNM 43, 1967), Dwyer--Spali#("\u{0144}")ski, *Homotopy Theories and Model Categories* (Handbook of Algebraic Topology, 1995), and Hovey, *Model Categories* (AMS, 1999). Quasicategories, Straightening--Unstraightening, and the Cobordism Hypothesis follow Joyal, *Quasi-categories and Kan Complexes* (*J. Pure Appl. Algebra*, 2002), Lurie, *Higher Topos Theory* (Princeton, 2009), Lurie, *On the Classification of Topological Field Theories* (2009), and Riehl--Verity, *Elements of $infinity$-Category Theory* (Cambridge, 2022). Homotopy Type Theory and Univalence follow The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of Mathematics* (IAS, 2013), and Rijke, *Introduction to Homotopy Type Theory* (Cambridge, 2025).
] <p2-dih-ref>

== Exercises <p2-dih-sec-exercises>

#exercise("Short exact sequences of complexes become distinguished triangles in D(A)")[
  Let $0 -> X^bullet ->^u Y^bullet ->^v Z^bullet -> 0$ be a short exact sequence in $"Ch"(cal(A))$. Verify that the map $q : op("Cone")(u) -> Z^bullet$ defined in degree $n$ by $q^n(x, y) := v^n(y)$ is a cochain map, prove that $q$ is a quasi-isomorphism (for instance by showing that $q$ is surjective with kernel $ker(q) tilde.equiv op("Cone")(op("id")_X)$, which is contractible and hence acyclic; alternatively, compare the long exact sequences of $0 -> Y -> op("Cone")(u) -> X[1] -> 0$ and $0 -> X -> Y -> Z -> 0$ via the Five Lemma, accounting for the sign $delta_Z^n compose H^n(q) = -H^n(p)$ induced by the cone differential), and deduce that every short exact sequence in $"Ch"(cal(A))$ induces a distinguished triangle $X ->^u Y ->^v Z -> X[1]$ in $D(cal(A))$.
] <p2-dih-exer-cone-exact>

#exercise("The retract argument and lifting characterization in model categories")[
  Let $f = p compose i$ be a factorization in a category $cal(M)$.
  + Prove the *retract argument*: if $f$ has the left lifting property against $p$, then $f$ is a retract of $i$ in the arrow category; dually, if $f$ has the right lifting property against $i$, then $f$ is a retract of $p$.
  + Deduce from (MC3)--(MC5) that in any Quillen model category $(cal(M), W, F, C)$, a morphism lies in $C$ if and only if it has the left lifting property against $F inter W$, and lies in $C inter W$ if and only if it has the left lifting property against $F$. Conclude that $W$ and $F$ uniquely determine $C$.
] <p2-dih-exer-retract-arg>

#exercise("Nerves of 1-categories and unique inner horn filling")[
  Let $cal(A)$ be a small $1$-category and $N(cal(A)) in "sSet"$ its nerve.
  + Prove that every inner horn $Lambda^n_k -> N(cal(A))$ ($0 < k < n$, $n >= 2$) admits a *unique* filler $Delta^n -> N(cal(A))$.
  + Prove that $N(cal(A))$ is a Kan complex (satisfies outer horn filling for $k = 0$ and $k = n$ as well) if and only if $cal(A)$ is a groupoid.
] <p2-dih-exer-nerve-horn>

#exercise("Contractibility of path spaces and characterization of h-propositions")[
  Working in intensional Martin-L#("\u{00F6}")f type theory using only the $J$-eliminator (without assuming UIP or univalence):
  + Prove that for any type $A$ and any $x : A$, the based path space $Sigma_(y : A) (x =_A y)$ is contractible with center $(x, op("refl")_x)$.
  + Prove that a type $P$ is an h-proposition ($Pi_(x, y : P) op("isContr")(x =_P y)$) if and only if $Pi_(x, y : P) (x =_P y)$ is inhabited. (Hint: for the reverse direction, use the argument of @p2-dih-thm-hedberg with a constant map $f_(x, y)$ constructed from the witness of $Pi_(u, v : P) (u =_P v)$.)
  + Show that if $A$ is a retract of a contractible type $B$ (maps $r : B -> A$, $s : A -> B$ with $Pi_(a : A) (r(s(a)) =_A a)$), then $A$ is contractible.
] <p2-dih-exer-hott-contractible>

#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Grothendieck's Galois Theory <p10-note-galois>

Two of the flagship classification theorems in this textbook share an uncanny structural mirror. In #part-ref(<ext3B>, [Part IV Chapter 4]), intermediate fields of a finite Galois extension $L slash k$ stand in inclusion-reversing bijection with subgroups of $op("Gal")(L slash k)$, with normal subextensions corresponding to normal subgroups. In #part-ref(<co4-unit-topology>, [Part V Chapter 3]), connected covering spaces of a well-behaved pointed space $(X, x_0)$ stand in bijection with conjugacy classes of subgroups of $pi_1 (X, x_0)$, with regular coverings corresponding to normal subgroups.

In SGA 1, Grothendieck stripped away both polynomials and loops to prove that *both correspondences are instances of a single categorical equivalence*: any *Galois category* $(cal(C), F)$ is equivalent to the category of finite discrete sets equipped with a continuous action of a profinite fundamental group $pi_1 (cal(C), F) := op("Aut")(F)$. This single framework simultaneously unifies finite and infinite field Galois theory, finite covering spaces, and the #("\u{00E9}")tale fundamental group of schemes (@ag-unit-schemes), while connecting arithmetic geometry directly to the profinite test spaces of #note-ref(<p5-note-condensed>, [Part V Extended Note 5]).

== One Theorem Behind Fields, Coverings, and Schemes <p10-gal-sec-table>

#data-table(
  (
    ([Field Galois theory (#part-ref(<ext3B>, [Part IV]))],
      [$op("FEt")(k)^op$ (opposite of finite #("\u{00E9}")tale / separable $k$-algebras)],
      [$A |-> op("Hom")_(k"-Alg")(A, k^"sep")$],
      [$op("Gal")(k^"sep" slash k) = limits(lim)_(arrow.l.long) op("Gal")(L slash k)$],
      [Connected objects = finite separable extensions $E slash k$]),
    ([Covering spaces (#part-ref(<co4-unit-topology>, [Part V]))],
      [$op("FinCov")(X)$ (finite covering spaces of connected $X$, including the zero-sheeted covering)],
      [$(p : Y -> X) |-> p^(-1)(x_0)$],
      [$hat(pi_1 (X, x_0))$ (profinite completion of $pi_1$)],
      [Connected objects = connected finite coverings]),
    ([#("\u{00C9}")tale coverings (@ag-unit-schemes)],
      [$op("FEt")(S)$ (finite #("\u{00E9}")tale covers of connected scheme $S$)],
      [$(Y -> S) |-> op("Hom")_S (op("Spec")(overline(k)), Y)$],
      [$pi_1^"et" (S, overline(s))$ (#("\u{00E9}")tale fundamental group)],
      [For $S = op("Spec")(O_K)$, encodes unramified extensions]),
  ),
  columns: (1.05fr, 1.3fr, 1.15fr, 1.15fr, 1.15fr),
  header: ([Setting], [Galois category $cal(C)$], [Fiber functor $F$], [Fundamental group $pi_1 (cal(C), F)$], [Connected objects]),
  size: 9pt,
  inset: 4.5pt,
)

== Axioms of a Galois Category and Connected Decomposition <p10-gal-sec-axioms>

#definition("Galois category and fiber functor")[
  A *Galois category* is an essentially small category $cal(C)$ equipped with a *fiber functor* $F : cal(C) -> op("FinSet")$ (to finite sets) satisfying Grothendieck's six axioms:
  + $cal(C)$ has a terminal object and finite fiber products (equivalently, all finite limits);
  + $cal(C)$ has an initial object, finite coproducts, and quotients by finite groups of automorphisms (equivalently, finite colimits of this shape);
  + every morphism $u : X -> Y$ in $cal(C)$ factors as $X ->^(p) Z ->^(i) Y$ where $p$ is an epimorphism and $i$ is a monomorphism identifying $Z$ with a direct summand of $Y$ ($Y tilde.equiv Z union.sq Z'$);
  + $F$ preserves finite limits (terminal object and pullbacks);
  + $F$ preserves finite coproducts, epimorphisms, and quotients by finite automorphism groups;
  + $F$ is *conservative*: a morphism $u$ in $cal(C)$ is an isomorphism iff $F(u)$ is a bijection.
] <p10-gal-def-galois-cat>

#definition("Connected and Galois objects")[
  Let $(cal(C), F)$ be a Galois category.
  + An object $X in cal(C)$ is *connected* if $X$ is not initial and admits no decomposition $X tilde.equiv X_1 union.sq X_2$ with both $X_1, X_2$ non-initial (equivalently, $X$ has no proper non-initial subobjects).
  + A connected object $X in cal(C)$ is a *Galois object* if its automorphism group $op("Aut")_cal(C) (X)$ acts transitively on the fiber $F(X)$ (equivalently, since the action of $op("Aut")_cal(C)(X)$ on $F(X)$ is always free for connected $X$, iff $|op("Aut")_cal(C) (X)| = |F(X)|$).
] <p10-gal-def-connected-galois>

#proposition("Decomposition into connected objects and pro-representability")[
  In every Galois category $(cal(C), F)$:
  + Every object $X in cal(C)$ decomposes uniquely (up to permutation and isomorphism) as a finite coproduct of connected objects, bounded in number by $|F(X)|$.
  + For every connected object $X$, there exists a Galois object $Y$ admitting an epimorphism $Y -> X$ (the *Galois closure* of $X$).
  + The fiber functor $F$ is *pro-representable* by a cofiltered inverse system $(X_i)_(i in I)$ of pointed Galois objects (equipped with $x_i in F(X_i)$): naturally in $Y in cal(C)$,
    $
      F(Y) tilde.equiv limits(lim)_(arrow.r.long_(i in I)) op("Hom")_cal(C) (X_i, Y).
    $
] <p10-gal-prop-decomp>

#proof-sketch[
  Since $F$ preserves finite coproducts and reflects isomorphisms, any decomposition $X = X_1 union.sq X_2$ with non-initial summands strictly decreases $|F(X_k)| < |F(X)|$, giving finite connected decomposition by induction on $|F(X)|$. For any connected $X$ and any two points $x, y in F(X)$, the action of $op("Aut")(X)$ on $F(X)$ is free because the equalizer of two automorphisms agreeing at a point is a non-initial subobject of connected $X$, hence all of $X$. Taking the connected component of $(x_1, dots, x_n) in F(X)^n$ (listing all elements of $F(X)$) inside the $n$-fold product $X^n$ produces a Galois closure $Y -> X$. Indexing pointed Galois objects $(X_i, x_i)$ by morphisms respecting the basepoints produces a cofiltered system whose colimit of representable functors recovers $F$.
] <p10-gal-proof-decomp>

== The Profinite Fundamental Group and Main Equivalence <p10-gal-sec-main>

#definition("The profinite fundamental group of a Galois category")[
  For a Galois category $(cal(C), F)$, define its *fundamental group* to be the group of natural automorphisms of the fiber functor:
  $
    pi_1 (cal(C), F) := op("Aut")(F).
  $
  Equipping $pi_1 (cal(C), F)$ with the coarsest topology making all evaluation actions $pi_1 (cal(C), F) -> op("Sym")(F(X))$ continuous (for discrete finite sets $F(X)$) gives a canonical isomorphism of topological groups
  $
    pi_1 (cal(C), F) tilde.equiv limits(lim)_(arrow.l.long_(i in I)) op("Aut")_cal(C) (X_i)^op,
  $
  making $pi_1 (cal(C), F)$ a *profinite group* (in particular, a Stone space in $op("ProFin")$ as in #note-ref(<p5-note-condensed>, [Part V Extended Note 5])).
] <p10-gal-def-pi1>

#theorem("Grothendieck's main theorem of Galois categories")[
  Let $(cal(C), F)$ be a Galois category and let $G = pi_1 (cal(C), F) = op("Aut")(F)$ with its profinite topology. For every $X in cal(C)$, the natural action of $G$ on the finite discrete set $F(X)$ is continuous, and the lifted functor
  $
    tilde(F) : cal(C) -> op("FinSet")_G
  $
  into the category of finite discrete $G$-sets with continuous $G$-action is an *equivalence of categories*.
] <p10-gal-thm-main-equiv>

#proof-sketch[
  The topology on $G$ makes each action on $F(X)$ continuous. For each pointed Galois object $(X_i,x_i)$,
  the inverse limit description of $G$ gives a transitive action on $F(X_i)$ with open normal stabilizer
  $U_i = op("Stab")_G (x_i)$ and $F(X_i) tilde.equiv G slash U_i$.

  *Descent from a Galois object.* Let $p : W -> X$ be an epimorphism with $W$ Galois and let $H$ be the
  subgroup of $op("Aut")_cal(C)(W)$ satisfying $p compose h = p$. Two points in a fiber of $F(p)$ differ by
  an automorphism $h$ of $W$. Then $p compose h$ and $p$ agree at a point of $F(W)$, so their equalizer is
  a non-initial subobject of the connected object $W$ and they coincide. Thus $H$-orbits are precisely
  the fibers of $F(p)$. Since $F$ sends epimorphisms to surjections, preserves finite group quotients,
  and reflects isomorphisms, $W slash H -> X$ is an isomorphism. In particular, a map out of $W$ whose
  fiber map is constant on the fibers of $F(p)$ descends to $X$: the equalizer argument makes it invariant under $H$.

  *Full faithfulness.* A map out of $X_i$ is determined by the image of $x_i$, by the equalizer argument.
  To realize any $y in F(Y)^(U_i)$, use pro-representability to choose a map $X_j -> Y$ sending $x_j$ to $y$,
  and pass to a common pointed refinement $X_k$ of $X_i$ and $X_j$. The resulting map $X_k -> Y$ sends
  $g x_k$ to $g y$ for every $g in G$. As $y$ is fixed by $U_i$, this image depends only on $g x_i$; descent
  along $X_k -> X_i$ gives the desired map $X_i -> Y$. The refinement map is an epimorphism: its source
  is non-initial and its image is a summand of the connected target. For any connected $X$, take a Galois
  epimorphism $W -> X$. An equivariant map $F(X) -> F(Y)$ lifts after composition with $F(W) -> F(X)$ by
  the case just proved. It descends to $X$ by the same quotient argument. Connected decomposition and
  preservation of finite coproducts give full faithfulness for all sources.

  *Essential surjectivity.* A finite continuous $G$-set decomposes into orbits $G slash U$ for open subgroups
  $U subset.eq G$. The $U_i$ form a neighborhood basis at the identity: by pro-representability a finite list
  of points in fibers can all be expressed as images of a single pointed Galois object, using a common
  refinement. Choose $i$ with $U_i subset.eq U$. Then $G slash U$ is the quotient of $F(X_i)$ by the
  right action of $U slash U_i$, corresponding to a subgroup of $op("Aut")_cal(C)(X_i)$ through the
  opposite-group identification. The categorical quotient realizes the orbit, and coproducts realize their
  disjoint unions.
] <p10-gal-proof-main-equiv>

#corollary("Universal Galois correspondence")[
  Under the equivalence $tilde(F) : cal(C) tilde.equiv op("FinSet")_G$ of @p10-gal-thm-main-equiv:
  + connected objects of $cal(C)$ correspond to transitive finite continuous $G$-sets $G slash U$, hence (up to isomorphism) to conjugacy classes of *open subgroups* $U subset.eq G$;
  + Galois objects of $cal(C)$ correspond to *open normal subgroups* $N lt.closed.eq G$, with $op("Aut")_cal(C)(X)^op tilde.equiv G slash N$;
  + any other fiber functor $F'$ is naturally isomorphic to $F$. The set of such natural isomorphisms is a torsor
    under precomposition by $op("Aut")(F)$. A choice $alpha : F -> F'$ identifies the fundamental groups by
    $g |-> alpha g alpha^(-1)$; a different choice changes this isomorphism by an inner automorphism. This is the
    analogue of basepoint change for $Pi_1 (X)$ (#note-ref(<p5-note-categorical>, [Part V Extended Note 4])).
] <p10-gal-cor-subgroup-corr>

== Recovering Classical Galois Theory and Coverings <p10-gal-sec-examples>

#example("Finite and infinite field Galois theory")[
  Fix a field $k$ and a separable closure $k^"sep"$. A finite-dimensional $k$-algebra $A$ is *#("\u{00E9}")tale* iff $A tilde.equiv E_1 times dots times E_r$ is a finite product of finite separable field extensions of $k$. Then $cal(C) = op("FEt")(k)^op$ with fiber functor $F(A) = op("Hom")_(k"-Alg")(A, k^"sep")$ is a Galois category: connected objects are single finite separable extensions $E slash k$, Galois objects are finite Galois extensions $L slash k$, and $pi_1 (op("FEt")(k)^op, F) tilde.equiv op("Gal")(k^"sep" slash k)$ with the Krull topology! Thus @p10-gal-cor-subgroup-corr simultaneously recovers finite Galois theory (#part-ref(<ext3B>, [Part IV Chapter 4])) and Krull's correspondence between arbitrary intermediate extensions of $k^"sep" slash k$ and *closed* subgroups of $op("Gal")(k^"sep" slash k)$ (formed as intersections of open subgroups).
] <p10-gal-ex-fields>

#example("Finite covering spaces and the profinite completion of pi_1")[
  Let $X$ be a connected, locally path-connected, semilocally simply connected topological space with basepoint
  $x_0$ (#part-ref(<co4-unit-topology>, [Part V Chapter 3])). Here $op("FinCov")(X)$ includes the zero-sheeted
  covering $emptyset -> X$ as well as the finite-sheeted surjective covering spaces of Part V. With fiber
  functor $F(p : Y -> X) = p^(-1)(x_0)$ this is a Galois category. Because $F$ takes values in *finite* sets,
  its automorphism group sees only finite quotients of $pi_1 (X, x_0)$:
  $
    pi_1 (op("FinCov")(X), F) tilde.equiv limits(lim)_(arrow.l.long_(N lt.closed.eq pi_1, [pi_1 : N] < infinity)) pi_1 (X, x_0) slash N = hat(pi_1 (X, x_0)).
  $
  For example, for the circle $S^1$, $pi_1 (S^1) = ZZ$, while its Grothendieck fundamental group is the profinite completion $hat(ZZ) tilde.equiv product_p ZZ_p$---which is also the absolute Galois group of every finite field $op("Gal")(overline(FF)_q slash FF_q) tilde.equiv hat(ZZ)$!
] <p10-gal-ex-coverings>

#reference-note[
  See A. Grothendieck, *Rev#("\u{00EA}")tements #("\u{00E9}")tales et groupe fondamental* (SGA 1), Expos#("\u{00E9}") V,
  and T. Szamuely, *Galois Groups and Fundamental Groups* (2009), Ch. 5. The Lean 4 companion module
  `AlgebraicGeometryAndNumberTheory.GrothendieckGalois` uses `Mathlib.CategoryTheory.Galois` for the
  categorical definitions (#ref(<p10-gal-def-galois-cat>)), connected decomposition, pro-representability,
  the topology on $op("Aut")(F)$,
  the main equivalence, and the stabilizer descriptions of connected and Galois objects. Its monodromy
  abbreviation assumes an abstract Galois category; it does not construct the category of topological coverings.
]

== Exercises <p10-gal-sec-exercises>

#exercise("Why open subgroups appear instead of arbitrary subgroups")[
  Give an example of a subgroup of $hat(ZZ) tilde.equiv op("Gal")(overline(FF)_p slash FF_p)$ that is *not* closed (hence not open), and explain why a non-open subgroup of index $2$ in a profinite group cannot correspond to a continuous $G$-action on a 2-element discrete set.
] <p10-gal-exer-open-subgroups>

#exercise("Connectedness of finite \u{00E9}tale algebras")[
  Prove that for a field $k$, a finite #("\u{00E9}")tale $k$-algebra $A tilde.equiv E_1 times dots times E_r$ is connected in $op("FEt")(k)^op$ iff $r = 1$ (i.e., $A$ is a field), and verify that $|op("Aut")_k (L)| = |op("Hom")_k (L, k^"sep")|$ iff $L slash k$ is a Galois extension.
] <p10-gal-exer-fet>

#exercise("Fundamental group of a point and of Spec(R)")[
  Compute $pi_1 (cal(C), F)$ when $cal(C) = op("FinSet")$ with $F = "id"$ (corresponding to $op("Spec")(CC)$ or a simply connected space), and verify that for $k = RR$, $op("FEt")(RR)^op$ has $pi_1 tilde.equiv ZZ slash 2 ZZ$.
] <p10-gal-exer-real>

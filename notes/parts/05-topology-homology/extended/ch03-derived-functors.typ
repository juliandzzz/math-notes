#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, example, proof-sketch, exercise, reference-note
#import "/notes/common/diagrams.typ": dgm-img

= Derived Functors, Ext, Tor and Spectral Sequences <p5-note-derived>
In Chapter 5, $op("Hom")$ is only left exact and $times.o$ is only right exact. Two constructions measure and organize the
resulting obstructions: derived functors $L_i F$ and $R^i F$ built from projective and injective resolutions extend
one-sided exact functors into long exact sequences (producing $op("Ext")$ and $op("Tor")$), and spectral sequences
approximate the cohomology of a filtered or double complex page by page. Only short computations are proved in full
below; the main existence and convergence theorems carry hypotheses, proof sketches, and references to the Stacks
Project's Homological Algebra chapter.

== Additive Functors and Resolutions <co4-xb-sec-derived>

#par[
  Projective and injective objects, enough-object conditions, and projective resolutions are defined in
  @co4-u3-def-projective and @co4-u3-def-resolution; injective resolutions are the dual.
] <co4-xb-def-projective>

Every left or right exact functor is additive, while an arbitrary additive functor need not preserve kernels or cokernels
(Stacks #("\u{00A7}")7); derived functors measure that failure on resolutions.

#definition([Derived functors])[
  Let $F : A -> B$ be additive and let $A$ have enough projectives. For a projective resolution $P_* -> M$ put
  $L_i F(M) = H_i (F(P_*))$, the *left derived functors* of $F$. If $F$ is left exact and $A$ has enough injectives, then
  for an injective resolution $N -> I^*$ put $R^i F(N) = H^i (F(I^*))$, the *right derived functors*.
] <co4-xb-def-derived>

#proposition([Independence of the resolution])[
  Any two projective resolutions of $M$ are chain homotopy equivalent, and a morphism $f : M -> M'$ lifts to a map of
  resolutions unique up to chain homotopy. Hence $L_i F(M)$ is well defined up to canonical isomorphism and
  $M |-> L_i F(M)$ is a functor; dually for $R^i F$.
] <co4-xb-prop-well-defined>
#proof-sketch[
  We lift $f : M -> M'$ one degree at a time from projective resolutions $P_* ->^(epsilon) M -> 0$ and $P'_* ->^(epsilon') M' -> 0$. At $i = 0$, exactness makes the augmentation $epsilon' : P'_0 arrow.r.twohead M'$ epic, so projectivity of $P_0$ lifts $f compose epsilon$ to $f_0 : P_0 -> P'_0$ with $epsilon' compose f_0 = f compose epsilon$. For $i >= 1$, once $f_(i-1)$ is built (setting $f_(-1) = f$, $d_0 = epsilon$, $d'_0 = epsilon'$), the relation $d'_(i-1) compose f_(i-1) compose d_i = f_(i-2) compose d_(i-1) compose d_i = 0$ restricts $f_(i-1) compose d_i$ to a morphism $u_i : P_i -> Z_(i-1)(P'_*) = ker d'_(i-1)$:
  #dgm-img("part5-ext-ch03-comparison-lift")
  Exactness of $P'_*$ at $P'_(i-1)$ makes $q'_i : P'_i arrow.r.twohead Z_(i-1)(P'_*)$ epic, and projectivity of $P_i$ lifts $u_i$ across $q'_i$ to $f_i : P_i -> P'_i$ with $d'_i compose f_i = f_(i-1) compose d_i$. If $f_*, g_*$ are two lifts of $f$, their difference $k_* = f_* - g_*$ lifts $0 : M -> M'$, and the same inductive lifting across $P'_(i+1) arrow.r.twohead Z_i (P'_*)$ constructs a chain homotopy $h_i : P_i -> P'_(i+1)$ with $d'_(i+1) h_i + h_(i-1) d_i = k_i$. Stacks #("\u{00A7}")13 and #("\u{00A7}")28 give the full argument for modules and general abelian categories (injective case dual, #("\u{00A7}")27).
]

== Delta-Functors and Universality <co4-xb-sec-delta>

#definition([Cohomological $delta$-functor])[
  A *cohomological $delta$-functor* from $A$ to $B$ is a sequence of additive functors $F^n : A -> B$, $n >= 0$, with
  morphisms $delta : F^n (C) -> F^(n+1)(A)$ for every short exact sequence $0 -> A -> B -> C -> 0$, such that
  the sequence is exact:
  $
    0 &-> F^0(A) -> F^0(B) -> F^0(C)\
    &->^delta F^1(A) -> dots
  $
  and $delta$ is natural in morphisms of short exact
  sequences; a morphism $F -> G$ is a family of natural transformations commuting with the $delta$'s, and $F$ is
  *universal* if every $F^0 -> G^0$ extends uniquely to a morphism $F -> G$.
] <co4-xb-def-delta>

#theorem([Derived functors form a universal $delta$-functor])[
  Let $F : A -> B$ be left exact and let $A$ have enough injectives. Then $(R^n F, delta)$, with $delta$ induced by the
  snake lemma applied to a short exact sequence of injective resolutions, is a universal cohomological $delta$-functor
  with $R^0 F tilde.equiv F$.
] <co4-xb-thm-derived-universal>
#proof-sketch[
  Exactness of $0 -> F(A) -> F(B) -> F(C)$ is left exactness, and the connecting maps come from the snake lemma; only
  universality is substantive. An injective $I$ has $R^n F(I) = 0$ for $n > 0$, so $F$ is effaceable and
  Stacks Lemma 12.4 applies. The construction itself, $R^n F = H^n compose F$ on injective resolutions, is standard;
  the full proof lives in the Stacks Project's Derived Categories chapter, outside the downloaded excerpt, and is cited.
]

== Ext, Tor and Yoneda Extensions <co4-xb-sec-ext-tor>

#par[
  The Core Ext and Tor groups are the right and left derived functors of Hom and tensor, respectively; see
  @co4-u3-def-ext.
] <co4-xb-def-ext-tor>

The two projective-resolution computations of Tor, using a resolution of either argument, agree by *balancing*.

#theorem([Long exact sequences])[
  Every short exact sequence $0 -> M' -> M -> M'' -> 0$ of $R$-modules gives natural exact sequences
  $ 0 -> op("Hom")(M'', N) -> op("Hom")(M, N) -> op("Hom")(M', N) -> op("Ext")^1(M'', N) -> dots $
  and
  $
    dots -> op("Ext")^n (M'', N) &-> op("Ext")^n (M, N) -> op("Ext")^n (M', N) \
    &-> op("Ext")^(n+1) (M'', N) -> dots,
  $
  and similarly in the second variable; Tor gives the analogous sequences, the connecting map lowering degree.
] <co4-xb-thm-ext-les>
#proof-sketch[
  Apply the snake lemma to the short exact sequence of complexes obtained by applying $op("Hom")(-, N)$ or $times.o N$ to
  projective resolutions, using that $op("Ext")^n (P, N) = 0 = op("Tor")_n (P, N)$ for $n > 0$ and $P$ projective; Stacks #("\u{00A7}")12
  and #("\u{00A7}")28 give the argument in the $delta$-functor language of @co4-xb-sec-delta.
]

While @co4-u3-def-ext defines $op("Ext")_R^1 (M, N)$ via projective resolutions and @co4-unit-homalg's reference note only records its set-theoretic extension interpretation via Stacks #("\u{00A7}")6, the theorem below establishes the full group isomorphism:

#theorem([Yoneda description of $op("Ext")^1$])[
  For $R$-modules $M, N$ the group $op("Ext")_R^1 (M, N)$ is in bijection with the set of equivalence classes of short exact
  sequences $0 -> N -> E -> M -> 0$, the group law being the Baer sum and the zero class the split extension.
] <co4-xb-thm-yoneda-ext>
#proof-sketch[
  For an extension $0 -> N -> E -> M -> 0$, the associated class is $delta("id"_N)$ for its connecting map
  $delta : op("Hom")_R (N, N) -> op("Ext")_R^1 (M, N)$. To see the bijection, choose a projective presentation
  $0 -> K -> P -> M -> 0$. A lift $P -> E$ restricts to a map $K -> N$, well defined modulo restrictions of
  maps $P -> N$. Conversely, pushing out the presentation along $K -> N$ gives the extension. Thus the group
  is $op("Hom")_R (K, N)$ modulo those restrictions, and adding representatives gives the Baer sum; the zero
  class gives a split extension (Stacks #("\u{00A7}")6).
]

#par[
  See @co4-u3-ex-ext and @co4-u3-ex-tor for the cyclic Ext and Tor computations.
] <co4-xb-ex-ext-tor>

== Spectral Sequences: Definition and Convergence <co4-xb-sec-spectral>

#definition([Spectral sequence])[
  A *spectral sequence* in $A$ is a sequence $(E_r, d_r)_(r >= r_0)$ of objects with $d_r compose d_r = 0$ and
  $E_(r+1) tilde.equiv op("ker") d_r \/ op("im") d_r$. In the bigraded version one uses a family $E_r^(p,q)$ instead of a
  single object: at each bidegree the next page is the kernel of the outgoing differential modulo the image of
  the incoming one. The differential is

  $ d_r : E_r^(p,q) -> E_r^(p + r, q - r + 1), $

  in the cohomological indexing of Stacks #("\u{00A7}")20. It raises total degree by one; for the usual increasing
  filtration on a homological complex, the bidegree is $(-r, r - 1)$.
] <co4-xb-def-spectral>

#definition([Convergence])[
  Write $E_r = Z_r \/ B_r$, put $Z_infinity = inter_r Z_r$ and $B_infinity = union_r B_r$ inside $E_(r_0)$, and $E_infinity = Z_infinity \/ B_infinity$ when these
  exist. The sequence is *regular* if for all $p, q$ the maps $d_r^(p,q)$ vanish for large $r$, and *bounded* if only
  finitely many $E_(r_0)^(p,n-p)$ are nonzero for each $n$. It *converges* to a graded object $H^*$ if it is regular, the
  induced filtration on each $H^n$ is finite and exhaustive, and $op("gr")^p H^n tilde.equiv E_infinity^(p,n-p)$ for all $p, n$; one writes
  $ E_r^(p,q) => H^(p+q). $
] <co4-xb-def-convergence>

== The Spectral Sequence of a Filtered Complex <co4-xb-sec-filtered>

#definition([Filtered complex])[
  A *filtered complex* $(K^*, F)$ is a complex of $A$ with a decreasing filtration
  $dots subset F^(p+1) K^n subset F^p K^n subset dots subset K^n$ by subcomplexes. Its associated graded is
  $op("gr")^p K^n = F^p K^n \/ F^(p+1) K^n$, and $op("gr")^p K^*$ is again a complex.
] <co4-xb-def-filtered>

#theorem([Spectral sequence of a filtered complex])[
  Let $(K^*, F)$ be a filtered complex of an abelian category. There is a spectral sequence with
  $E_0^(p,q) = op("gr")^p K^(p+q)$ and $d_0$ induced by the differential of $K$, so that
  $E_1^(p,q) = H^(p+q)(op("gr")^p K^*)$ and $d_1$ is the boundary map of the short exact sequence
  $
    0 &-> op("gr")^(p+1) K^* -> F^p K^* \/ F^(p+2) K^*\
    &-> op("gr")^p K^* -> 0
  $
  The differentials satisfy
  $d_r : E_r^(p,q) -> E_r^(p+r, q-r+1)$. When the intersections and unions defining $E_infinity$ exist in the ambient
  category, $op("gr")^p H^n (K^*)$ is a subquotient of $E_infinity^(p,n-p)$ (Stacks #("\u{00A7}")24).
] <co4-xb-thm-filtered-ss>
#proof-sketch[
  The terms are $E_r^(p,q) = Z_r^(p,q) \/ B_r^(p,q)$, where the defining quotient is:
  $
    Z_r^(p,q) = (F^p K^(p+q) inter d^(-1)(F^(p+r) K^(p+q+1)) + F^(p+1) K^(p+q)) \/ F^(p+1) K^(p+q),
  $
  and the corresponding
  formula for boundaries, $d_r$ sending $z + F^(p+1)$ to $d z + F^(p+r+1)$. This is Stacks Lemma 24.2; the identification
  of $E_1$ is Stacks Lemma 24.3.
]

#theorem([Convergence for finite filtrations])[
  If in the situation of @co4-xb-thm-filtered-ss the filtration on each $K^n$ is finite, then the spectral sequence is
  bounded, the induced filtration on each $H^n (K^*)$ is finite, and $E_r^(p,q) => H^(p+q)(K^*)$: the sequence converges.
] <co4-xb-thm-filtered-converges>
#proof-sketch[
  Finiteness makes $E_0^(p,n-p)$ vanish for all but finitely many $p$, so the sequence is bounded and hence regular; then
  $Z_infinity = Z_r$ and $B_infinity = B_r$ for large $r$, and @co4-xb-thm-filtered-ss upgrades the subquotient statement to equality
  (Stacks Lemma 24.11, which also shows the induced filtration is finite).
]

== The Two Spectral Sequences of a Double Complex <co4-xb-sec-bicomplex>

#definition([Double complex and total complex])[
  A *double complex* $K^(*,*)$ is a bigraded object with maps $d_1 : K^(p,q) -> K^(p+1,q)$ and
  $d_2 : K^(p,q) -> K^(p,q+1)$ satisfying $d_1^2 = d_2^2 = 0$ and $d_1 d_2 + d_2 d_1 = 0$ (Stacks #("\u{00A7}")18). When
  the required coproducts exist (e.g. the category has countable coproducts or each diagonal has finite support), its
  *total complex* is $op("Tot")^n (K) = plus.o_(p+q=n) K^(p,q)$ with $d = d_1 + d_2$, so $d^2 = 0$.
] <co4-xb-def-bicomplex>

#theorem([The two spectral sequences])[
  Let $K^(*,*)$ be a double complex with the coproducts required for its total complex. The filtrations
  $F_I^p op("Tot")^n = plus.o_(i >= p) K^(i,n-i)$ and
  $F_(I I)^p op("Tot")^n = plus.o_(j >= p) K^(n-j,j)$ give two spectral sequences with $E_1^(p,q) = H^q (K^(p,*))$,
  $E_2^(p,q) = H_I^p H_(I I)^q (K)$ and, for the second, $E_1^(p,q) = H^q (K^(*,p))$,
  $E_2^(p,q) = H_(I I)^p H_I^q (K)$. If for every $n$ only finitely many $K^(p,q)$ with $p+q = n$ are nonzero, then both
  are bounded, the induced filtrations on $H^n (op("Tot")(K))$ are finite, and both converge to $H^*(op("Tot")(K))$.
] <co4-xb-thm-bicomplex-ss>
#proof-sketch[
  Apply @co4-xb-thm-filtered-ss to the two filtrations and identify the pages: for $F_I$ the graded pieces of the total
  complex at filtration $p$ are $K^(p,*)$, so $E_0^(p,q) = K^(p,q)$ with $d_0 = d_2$, giving $E_1^(p,q) = H_(I I)^q (K^(p,*))$ and $d_1 = d_1$;
  hence $E_2^(p,q) = H_I^p H_(I I)^q (K)$. For $F_(I I)$, $p$ fixes the second index, so $E_0^(p,q) = K^(q,p)$ with $d_0 = d_1$, giving $E_1^(p,q) = H_I^q (K^(*,p))$ and $d_1 = d_2$, hence $E_2^(p,q) = H_(I I)^p H_I^q (K)$ (as checked directly when only $K^(2,1) = k$ is nonzero, where the sole surviving term under $F_(I I)$ sits at $(p, q) = (1, 2)$). This is Stacks Lemma 25.1 and convergence is Lemma 25.3.
]

#example([A degeneration that computes a tensor product])[
  Let $V$ be a vector space over a field $k$, regarded as a complex concentrated in degree $0$, and let $B^*$ be any
  complex of $k$-vector spaces. Put $K^(0,q) = V times.o B^q$ and $K^(p,q) = 0$ for $p != 0$, with $d_2 = 1 times.o d_B$, so
  $op("Tot")^n (K) = V times.o B^n$. In the first spectral sequence, $E_0^(0,q) = V times.o B^q$ with $d_0 = 1 times.o d_B$ and
  $E_0^(p,q) = 0$ for $p != 0$; taking $d_0$-cohomology and using exactness of $V times.o -$ over the field $k$ gives
  $E_1^(0,q) = H^q (V times.o B^*) tilde.equiv V times.o H^q (B)$ and $E_1^(p,q) = 0$ for $p != 0$. Since $d_r$ raises $p$ by $r$ while
  $E_r^(p,q) = 0$ for $p != 0$, every $d_r$ with $r >= 1$ vanishes, so $E_1 = E_2 = E_infinity$, and convergence gives
  $H^n (V times.o B) tilde.equiv V times.o H^n (B)$: no page from $E_1$ onward has a nonzero differential, so the computation is complete.
] <co4-xb-ex-bicomplex>

== Derived Categories in Brief <co4-xb-sec-derived-cats>

Passing to resolutions is a functor only up to homotopy, so one localizes the complexes of $A$ by inverting
quasi-isomorphisms: the *derived category* $D(A)$ has the same objects, with morphisms obtained by formally adjoining
inverses to all quasi-isomorphisms. It is triangulated, the shift $[n]$ reindexes degrees, and
$op("Ext")_R^n (M, N) tilde.equiv op("Hom")_(D(R))(M, N[n])$; a left exact functor with enough injectives has a right derived functor
$R F : D^+(A) -> D^+(B)$ on complexes, and the spectral sequences above bookkeep the filtration on a total complex.

#reference-note[
  This material is outside the downloaded sources: Stacks #("\u{00A7}")13, #("\u{00A7}")14 and #("\u{00A7}")20 supply the classical ingredients, while
  localization, the triangulated structure and $R F$ are stated as facts; see #note-ref(<p5-note-categorical>, [Part V's Extended Note on categorical interpretations]).
]

== Exercises <co4-xb-sec-exercises>

#exercise([Exact functors have no higher derived functors])[(foundational) Show that if $F : A -> B$ is exact and $A$ has
  enough projectives, then $L_i F(M) = 0$ for $i > 0$, and dually $R^i F = 0$ for $i > 0$.] <co4-xb-exer-exact>

#exercise([Ext and Tor of cyclic groups])[Compute $op("Ext")_ZZ^1(ZZ \/ 2, ZZ \/ 4)$ and $op("Tor")_1^ZZ (ZZ \/ 4, ZZ \/ 6)$
  from free resolutions and check the answers against @co4-u3-ex-ext and @co4-u3-ex-tor.] <co4-xb-exer-cyclic>

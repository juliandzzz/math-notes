#import "/notes/common/template.typ": (
  definition, example, exercise, key-idea, proof, proof-sketch, proposition,
  recall, reference-note, remark, theorem,
)
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/10-algebraic-geometry/lib.typ": reading-guide

= Scheme Constructions: Fiber Products, Quasicoherent Sheaves, and Proj <ag-extA-scheme-constructions>

On affine charts, the main constructions of scheme theory reduce directly to the
commutative algebra of Chapters 1--5. Fiber products glue tensor products $A times.o_C B$
(@ag-extA-thm-affine-fiber-product), quasicoherent sheaves glue module
localizations $M_f$ (@ag-extA-thm-affine-qcoh), and $upright("Proj")(S)$ glues
degree-zero localizations $(S_f)_0$ away from the irrelevant ideal
(@ag-extA-thm-proj-scheme). On projective space, the #("\u{010C}")ech complex on the standard
affine cover computes $H^i (upright("P")^n_k, cal(O)(d))$
(@ag-extA-thm-projective-cohomology), while Yoneda's lemma identifies every
$S$-scheme with its functor of points; see @ag-extA-thm-yoneda. Unless stated
otherwise, rings are commutative and unital,
ring maps preserve the identity, and schemes are ordinary schemes (not algebraic
spaces).

#reading-guide((
  (
    [Fiber products and base change],
    [Stacks Project, *Schemes*, Ch. 26, #("\u{00A7}")#("\u{00A7}")15--18, tag 01H8; version `ed88ff78`],
    [#("\u{00A7}")1],
  ),
  (
    [Quasicoherent sheaves on affines and Proj],
    [Stacks Project, Ch. 26, #("\u{00A7}")#("\u{00A7}")7, 24; Ch. 27, #("\u{00A7}")9, tags 01H8 and 01LE; version `ed88ff78`],
    [#("\u{00A7}")#("\u{00A7}")2--3],
  ),
  (
    [Proj and projective space],
    [Stacks Project, *Constructions of Schemes*, Ch. 27, #("\u{00A7}")#("\u{00A7}")8--14, tag 01LE; version `ed88ff78`],
    [#("\u{00A7}")3],
  ),
  (
    [Functorial viewpoints],
    [Stacks Project, Ch. 26, #("\u{00A7}")#("\u{00A7}")15--18; Ch. 27, #("\u{00A7}")#("\u{00A7}")4, 11--16, tags 01H8 and 01LE; version `ed88ff78`],
    [#("\u{00A7}")#("\u{00A7}")1, 3--4],
  ),
  (
    [Twisting sheaves and projective cohomology],
    [Vakil, *The Rising Sea*, 21 October 2025 draft, Ch. 18, #("\u{00A7}")#("\u{00A7}")18.1--18.3; Stacks Project, Cohomology of Schemes, #("\u{00A7}")#("\u{00A7}")30.2, 30.8, tags 01X8 and 01XS],
    [#("\u{00A7}")4],
  ),
))

== Fiber Products <ag-extA-sec-fiber-products>

Unlike a set-theoretic fiber product, the fiber product of schemes is a
categorical pullback whose affine coordinate ring is the tensor product
$A times.o_C B$ (@ag-extA-thm-affine-fiber-product), preserving base-change
equations and nilpotent structure.

#recall("Fiber product of schemes")[
  Specializing #part-ref(<co2-def-pullbacks>, [Part II, Chapter 4's pullback definition])
  to the category of schemes, given scheme morphisms $f : X -> S$ and $g : Y -> S$,
  a *fiber product* is a scheme $X times_S Y$ equipped with projections
  $p_1 : X times_S Y -> X$ and $p_2 : X times_S Y -> Y$ satisfying
  $f compose p_1 = g compose p_2$ that is universal among schemes $T$ with
  morphisms $h : T -> X$ and $k : T -> Y$ satisfying $f compose h = g compose k$.
]

#theorem("Fiber products of affine schemes")[
  Let $C -> A$ and $C -> B$ be unital ring maps. Then
  $ upright("Spec")(A) times_(upright("Spec")(C)) upright("Spec")(B)
  tilde.equiv upright("Spec")(A times.o_C B), $
  where the maps to $upright("Spec")(C)$ are induced by the given ring maps.
] <ag-extA-thm-affine-fiber-product>

#proof[
  The ring maps $A -> A times.o_C B$ and $B -> A times.o_C B$ give the two
  projections after reversing arrows with $upright("Spec")$. For any scheme $T$, a map
  $T -> upright("Spec")(A)$ is equivalent to a unital ring map
  $A -> Gamma(T, cal(O)_T)$, and similarly for $B$ and $C$. Compatibility over
  $upright("Spec")(C)$ says that the two maps out of $A$ and $B$ agree on $C$.
  The universal property of the tensor product gives a unique ring map
  $A times.o_C B -> Gamma(T, cal(O)_T)$ extending both. Reversing arrows again
  gives the unique map $T -> upright("Spec")(A times.o_C B)$ required by the
  fiber-product property.
]

#example("The affine plane as a fiber product")[
  The two projections from $upright("Spec")(k[x,y])$ to
  $upright("Spec")(k[x])$ and $upright("Spec")(k[y])$ correspond to the inclusions $k[x] -> k[x,y]$
  and $k[y] -> k[x,y]$. Since $k[x] times.o_k k[y] tilde.equiv k[x,y]$,
  $ upright("Spec")(k[x,y]) tilde.equiv upright("Spec")(k[x])
  times_(upright("Spec")(k)) upright("Spec")(k[y]). $
  Thus the product of two affine lines over $k$ is the affine plane.
] <ag-extA-ex-affine-plane>

#proposition("Base change of a closed subscheme")[
  Let $I$ be an ideal of $A$ and let $A -> B$ be a ring map. Then
  $ upright("Spec")(A slash I) times_(upright("Spec")(A)) upright("Spec")(B)
  tilde.equiv upright("Spec")(B slash I B). $
] <ag-extA-prop-base-change-closed>

#proof[
  By @ag-extA-thm-affine-fiber-product, the fiber product is the spectrum of
  $(A slash I) times.o_A B$. By @ag-c4-thm-right-exact, right-exactness gives
  the $A$-module isomorphism $(A slash I) times.o_A B tilde.equiv B slash I B$
  sending $(a+I) times.o b$ to the class of the image of $a$ times $b$ in
  $B slash I B$ (with inverse sending the class of $b$ to $(1+I) times.o b$),
  which is a unital ring isomorphism and therefore induces the stated scheme
  isomorphism under $upright("Spec")$.
]

Geometrically, base change carries the defining ideal $I subset.eq A$ of a closed
subscheme to the extended ideal $I B subset.eq B$. Only right-exactness of
$- times.o_A B$ enters $(A slash I) times.o_A B tilde.equiv B slash I B$, so no flatness hypothesis on
$A -> B$ is needed.

== Quasicoherent Sheaves <ag-extA-sec-quasicoherent>

An arbitrary sheaf of $cal(O)_X$-modules need not be determined on an affine open
$upright("Spec")(A)$ by its global sections. Quasicoherence isolates the sheaves
locally obtained from $A$-modules by localization $D(f) |-> M_f$, yielding an
equivalence with $A$-modules on every affine scheme (@ag-extA-thm-affine-qcoh).

#definition("Quasicoherent sheaf")[
  Let $X$ be a scheme and $cal(F)$ a sheaf of $cal(O)_X$-modules. It is
  *quasicoherent* if every point has an affine open neighborhood
  $U=upright("Spec")(A)$ on which $cal(F)$ is isomorphic to $tilde(M)$ for
  some $A$-module $M$. On principal opens,
  $tilde(M)(D(f))=M_f$, the localization of $M$ at the powers of $f$.
] <ag-extA-def-quasicoherent>

#theorem("Modules and quasicoherent sheaves on an affine scheme")[
  For any commutative ring $A$, the construction $M mapsto tilde(M)$ is an
  equivalence from $A$-modules to quasicoherent sheaves of
  $cal(O)_(upright("Spec")(A))$-modules. Its inverse is global sections:
  $Gamma(upright("Spec")(A),tilde(M)) tilde.equiv M$; every quasicoherent
  $cal(F)$ on $upright("Spec")(A)$ is isomorphic to
  $tilde(Gamma(upright("Spec")(A),cal(F)))$.
] <ag-extA-thm-affine-qcoh>

#proof-sketch[
  For an $A$-module $M$, define $tilde(M)$ on the basis of principal opens by
  $D(f) mapsto M_f$ with the canonical localization maps. The fraction
  equalities on overlaps give the sheaf condition, and the construction extends
  uniquely from this basis to all opens. The global sections on
  $D(1)=upright("Spec")(A)$ are $M$. Conversely, quasicoherence says that
  on each principal open $D(f)$ a sheaf is obtained by localizing its module of
  sections; the restriction maps identify these localizations on overlaps.
  Gluing those identifications gives the canonical isomorphism
  $cal(F) tilde.equiv tilde(Gamma(upright("Spec")(A),cal(F)))$. This is the affine
  module--sheaf correspondence; the proof sketch omits the denominator-clearing
  verification for a general principal-open cover.
]

#example("An ideal as a quasicoherent sheaf")[
  If $I$ is an ideal of $A$, then $tilde(I)$ is a quasicoherent ideal sheaf
  inside $cal(O)_(upright("Spec")(A))$. On $D(f)$ its sections are $I_f$.
  The quotient sheaf is $tilde(A/I)$, corresponding to the closed subscheme
  $upright("Spec")(A/I)$.
] <ag-extA-ex-ideal-sheaf>

#remark("Quasicoherent is not the same as coherent")[
  A quasicoherent sheaf is locally obtained from a module, with no finite
  generation assumption. Coherence adds finiteness conditions and requires
  hypotheses on the scheme for good permanence properties. The affine
  correspondence above is valid for arbitrary modules over arbitrary rings.
] <ag-extA-rem-qcoh-coherent>

== The Proj Construction <ag-extA-sec-proj>

In Core Chapter 8, homogeneous coordinates excluded the zero vector and
homogeneous ideals were read only through point sets. Scheme-theoretic
$upright("Proj")(S)$ encodes that exclusion algebraically by discarding
homogeneous primes containing the irrelevant ideal $S_+$, so every remaining
prime lies in an affine chart $D_+(f) = upright("Spec")((S_f)_0)$.

#definition("Proj of a graded ring")[
  Let $S=plus.o_(d>=0) S_d$ be a commutative nonnegatively graded ring, with irrelevant
  ideal $S_+=plus.o_(d>0) S_d$. The topological space
  $upright("Proj")(S)$ consists of homogeneous prime ideals $p$ of $S$ such
  that $S_+ subset.eq.not p$. For homogeneous $f in S_+$, define
  $ D_+(f)={p in upright("Proj")(S):f in.not p}. $
  These opens form a basis, and each is affine with coordinate ring
  $(S_f)_0$, the degree-zero part of the graded localization.
] <ag-extA-def-proj>

#theorem("The scheme structure on Proj")[
  The rings $(S_f)_0$ on the basis $D_+(f)$, with the natural localization maps
  on intersections, glue to a sheaf of rings. Together with
  $upright("Proj")(S)$ this is a scheme. For homogeneous $f,g$ of positive
  degree, $D_+(f) inter D_+(g)=D_+(f g)$.
] <ag-extA-thm-proj-scheme>

#proof-sketch[
  A homogeneous prime not containing $S_+$ omits at least one positive-degree
  homogeneous element, so the affine charts $upright("Spec")((S_f)_0)$ cover
  $upright("Proj")(S)$. On overlaps $D_+(f) inter D_+(g) = D_+(f g)$, the
  degree-zero localizations agree after inverting the other homogeneous
  element, giving compatible overlap identifications satisfying the cocycle
  condition. Applying @ag-c7-thm-gluing then glues these affine charts into a
  scheme $upright("Proj")(S)$ whose structure sheaf restricts on each $D_+(f)$
  to the indicated spectrum. The scheme proof is a sketch; see Stacks Project,
  *Constructions of Schemes*, Chapter 27, #("\u{00A7}")8.
]

#example("Proj of a polynomial ring in two variables")[
  Let $S=k[X_0,X_1]$ with its usual grading. The charts
  $D_+(X_0)=upright("Spec")(k[t])$ and
  $D_+(X_1)=upright("Spec")(k[s])$ have coordinates
  $t=X_1/X_0$ and $s=X_0/X_1$, with $s=t^(-1)$ on the overlap $D_+(X_0 X_1)$.
  This matches the two-chart gluing construction of $P^1_k$ in
  @ag-c7-ex-projective-line, identifying $upright("Proj")(k[X_0,X_1])$ with
  the projective line.
] <ag-extA-ex-proj-line>

#remark("Homogeneous ideals and saturation")[
  As noted after @ag-c8-def-equations, distinct homogeneous ideals can cut out
  the same projective algebraic set, so the point-set Nullstellensatz does not
  transfer naively to projective space. Passing to scheme-theoretic
  $upright("Proj")(S)$ for $S=k[X_0,dots,X_n]$ resolves this algebraically:
  the projective closed subscheme associated to a homogeneous ideal $I$
  depends only on its *saturation*
  $
    I^"sat"={f in S : (S_+)^m f subset.eq I " for some " m>=0}.
  $
  Saturated homogeneous ideals, rather than arbitrary homogeneous ideals, give
  the canonical ideal description of closed subschemes of $P^n_k$. For example,
  in $k[X_0,X_1]$ the ideals $(X_0^2,X_0 X_1)$ and $(X_0)$ have the same
  saturation and define the same projective subscheme, although they are not
  equal as graded ideals.
] <ag-extA-rem-saturation>

#theorem("Projective Nullstellensatz and saturation")[
  Let $k$ be algebraically closed and $S=k[X_0,dots,X_n]$ with its standard grading. Put $S_+=(X_0,dots,X_n)$. For a homogeneous ideal $J$, let $V_+(J)$ be its projective zero set and let $I(V_+(J))$ be the homogeneous ideal of forms vanishing there. Its saturation is
  $ J^"sat"={f in S : exists m >= 0, (S_+)^m f subset.eq J}. $
  The projective Nullstellensatz states
  $ I(V_+(J))=(sqrt(J))^"sat". $
  Closed subschemes of $upright("Proj")(S)$ correspond bijectively to saturated homogeneous ideals; $J$ defines the subscheme represented by $J^"sat"$.
] <ag-extA-thm-projective-nullstellensatz>

#proof-sketch[
  On the standard chart $D_+(X_i)$, dehomogenizing $J$ gives an ideal in the affine coordinate ring. The affine Nullstellensatz identifies the polynomials vanishing on that chart with the radical of the localized ideal. Clearing powers of $X_i$ over the finite standard cover shows that a homogeneous form vanishes on all of $V_+(J)$ exactly when some power of the irrelevant ideal times it lies in $sqrt(J)$; this is $(sqrt(J))^"sat"$. For closed subschemes, the associated ideal sheaf is obtained by localizing $J$ on these charts. Two ideals give the same sheaf exactly when these localizations agree, which is equivalent to equal saturations. Replacing an ideal by its saturation therefore gives the unique homogeneous representative.
]

For $S=k[X_0,X_1]$ and $J=(X_0^2,X_0 X_1)$, one has $J^"sat"=(X_0)$; the projective zero set is the point $[0:1]$, and its homogeneous vanishing ideal is $(X_0)$. For the irrelevant ideal $S_+$, $V_+(S_+)$ is empty and $S_+^"sat"=S$, in agreement with $I(emptyset)=S$. Saturation therefore handles both distinct equations for one subscheme and the empty projective locus.

The chart calculation makes the saturation example explicit. On $D_+(X_1)$, put $t=X_0/X_1$; dehomogenizing $J$ gives $(t^2,t)=(t)$, so the chart contains the reduced point $t=0$. On $D_+(X_0)$, the generator $X_0^2$ becomes a unit, so that chart is empty. These two charts recover the point $[0:1]$ and its ideal $(X_0)$. More generally, homogeneous ideals that differ only by elements killed after localizing on the standard charts define the same sheaf on $upright("Proj")$; saturation removes precisely this irrelevant-ideal ambiguity.

The same equality can be checked algebraically: $S_+ X_0=(X_0^2,X_0 X_1)=J$, so $X_0 in J^"sat"$. Conversely, $J subset.eq (X_0)$ and $(X_0)$ is saturated, hence $J^"sat" subset.eq (X_0)$. Therefore $J^"sat"=(X_0)$ exactly. This calculation shows both how an irrelevant-coordinate factor is removed and why the resulting homogeneous ideal, rather than the unsaturated input, is the canonical representative of the projective subscheme.

== Twisting Sheaves and #("\u{010C}")ech Cohomology <ag-extA-sec-cech>

Shifting the grading of $S = k[X_0,dots,X_n]$ produces the twisting line bundles
$cal(O)(d)$ on $upright("P")^n_k$. For $n>=1$ their global sections vanish when $d < 0$, while top
cohomology can be nonzero. Using the chain-complex and homology conventions of
#part-ref(<co4-u3-def-chain-complex>, [Part V, Chapter 5's chain-complex definition]) and
#part-ref(<co4-u3-def-homology>, [Part V, Chapter 5's homology definition]), the
#("\u{010C}")ech comparison theorem (@ag-extA-thm-cech-comparison) reduces derived-functor
sheaf cohomology on the separated scheme $upright("P")^n_k$ to a finite alternating
complex on the standard affine cover $D_+(X_i)$.

#definition("Graded modules and sheaves on Proj")[
  Let $S=k[X_0,dots,X_n]$ with its standard grading, and let $M$ be a
  $ZZ$-graded $S$-module. For a homogeneous $f in S_+$, the associated sheaf
  $tilde(M)$ on $upright("Proj")(S)$ has sections
  $ Gamma(D_+(f),tilde(M))=(M_f)_0, $
  with restriction maps induced by localization. In particular, on the standard
  chart $D_+(X_i)=upright("Spec")((S_(X_i))_0)$ it is the sheaf associated
  to the $(S_(X_i))_0$-module $(M_(X_i))_0$. Thus it is quasicoherent by the
  affine module--sheaf correspondence in @ag-extA-thm-affine-qcoh. The opens
  $D_+(X_0),dots,D_+(X_n)$ cover $upright("P")^n_k$. For every nonempty index set $I subset.eq {0,dots,n}$,
  their intersection indexed by $I$ is the basic affine open $D_+(X_I)$, where
  $X_I=product_(i in I) X_i$. More generally, the affine chart statement for
  $D_+(f)$ is @ag-extA-thm-proj-scheme.
] <ag-extA-def-proj-qcoh>

#definition("Twisting sheaves")[
  For $d in ZZ$, define the grading shift by $S(d)_r=S_(r+d)$ and set
  $cal(O)_(upright("P")^n_k)(d)=tilde(S(d))$. On $D_+(X_i)$, the localized
  shifted module has the degree-zero generator $X_i^d$, so this sheaf is locally
  free of rank one; it is the line bundle of degree $d$ on projective space.
] <ag-extA-def-twisting-sheaf>

#definition("\u{010C}ech complex and cohomology")[
  Let $X$ be covered by finitely many open sets $U_0,dots,U_m$, and let
  $cal(F)$ be a sheaf of abelian groups. For $p>=0$, set
  $ cal(C)^p (cal(U),cal(F))=product_(i_0<dots<i_p)
    Gamma(U_(i_0) inter dots inter U_(i_p),cal(F)), $
  taking the term to be zero if $p>m$. The coboundary is the alternating sum
  of restrictions
  $ (delta^p c)_(i_0 dots i_(p+1))=
    sum_(a=0)^(p+1)(-1)^a c_(i_0 dots hat(i_a) dots i_(p+1))|_(U_(i_0) inter dots inter U_(i_(p+1))), $
  where each component is restricted from the intersection with the omitted
  index to the full intersection. Pairwise cancellation gives
  $delta^(p+1) compose delta^p=0$, making $(cal(C)^bullet (cal(U), cal(F)), delta^bullet)$
  a cochain complex (the degree-$+1$ counterpart of #part-ref(<co4-u3-def-chain-complex>, [Part V, Chapter 5's chain-complex definition])).
  As in #part-ref(<co4-u3-def-homology>, [Part V, Chapter 5's homology definition]),
  its cohomology
  $H^p_"\u{010C}ech"(cal(U),cal(F))=ker(delta^p)/im(delta^(p-1))$
  is the #("\u{010C}")ech cohomology of this cover (with $im(delta^(-1))=0$ for $p=0$).
] <ag-extA-def-cech>

#definition("Sheaf cohomology")[
  For a sheaf $cal(F)$ of abelian groups on $X$, its sheaf cohomology is
  $H^q (X,cal(F))=R^q Gamma(X,cal(F))$, the right-derived functors of global
  sections; in degree zero this is $Gamma(X,cal(F))$. A quasicoherent
  $cal(O)_X$-module is regarded here as its underlying sheaf of abelian groups.
] <ag-extA-def-sheaf-cohomology>

#theorem("\u{010C}ech comparison for quasicoherent sheaves")[
  Let $X$ be a quasi-compact separated scheme, let $cal(F)$ be a
  quasicoherent $cal(O)_X$-module, and let $cal(U)=(U_0,dots,U_m)$ be a
  finite affine open cover. Then for every $q>=0$ the natural comparison map is
  an isomorphism
  $H^q_"\u{010C}ech"(cal(U),cal(F)) tilde.equiv H^q (X,cal(F)).$
] <ag-extA-thm-cech-comparison>

#proof-sketch[
  Since $X$ is separated, the intersection of two affine opens is affine: it
  is the inverse image of the diagonal under the map from their affine product,
  and the diagonal is closed. Iterating gives the same for each finite
  intersection $U_(i_0) inter dots inter U_(i_p)$. The restriction of a
  quasicoherent sheaf to any such affine is acyclic in positive degrees. The
  #("\u{010C}")ech-to-derived (acyclic-cover) spectral sequence has terms
  $E_1^(p,q)=product_(i_0<dots<i_p)
    H^q (U_(i_0) inter dots inter U_(i_p),cal(F))$
  and converges to $H^(p+q)(X,cal(F))$. All rows with $q>0$ vanish, so the
  $q=0$ row is exactly the #("\u{010C}")ech complex and the comparison is an isomorphism.
  Affine acyclicity and the acyclic-cover spectral sequence are standard
  cohomological inputs not reproved here; their exact
  hypotheses are respectively a quasicoherent sheaf on an affine scheme and
  a cover whose finite intersections are acyclic for that sheaf.
  See the reference note below for the corresponding Stacks Project tags.
]

#theorem("Cohomology of twists on projective space")[
  Let $k$ be a field, let $n>=1$, and put $S=k[X_0,dots,X_n]$. For every
  integer $d$, if $d>=0$ then $H^0(upright("P")^n_k,cal(O)(d)) tilde.equiv S_d$,
  and if $d<0$ then $H^0(upright("P")^n_k,cal(O)(d))=0$. For $0<i<n$ all
  $H^i (upright("P")^n_k,cal(O)(d))$ vanish.
  The top group is zero if $d>=-n$; if $d<=-n-1$, a basis is given by the
  classes represented by the Laurent monomials
  $ {X_0^(-b_0)dots X_n^(-b_n) : b_0,dots,b_n>=1,
    b_0+dots+b_n=-d}, $
  so its dimension is $binom(-d-1,n)$. All groups in degrees $i>n$ vanish.
  For $n=0$, $upright("P")^0_k$ is a point and $cal(O)(d)tilde.equiv cal(O)$, so
  $H^0=k$ for every $d$ and all higher cohomology vanishes.
] <ag-extA-thm-projective-cohomology>

#proof-sketch[
  Use the standard affine cover $U_i=D_+(X_i)$. For a nonempty set of indices
  $I$, write $X_I=product_(i in I)X_i$; then $U_I=D_+(X_I)$ is affine, so the
  #("\u{010C}")ech comparison theorem applies. Its degree-$p$ term for $cal(O)(d)$ is
  $product_(i_0<dots<i_p)(S_(X_(i_0)dots X_(i_p)))_d$, consisting of Laurent
  polynomials of total degree $d$ in which only variables indexed by the
  intersection may have negative exponents.

  Decompose this complex by Laurent monomials $X^a=X_0^(a_0)dots X_n^(a_n)$
  with total degree:
  $
    sum_(j=0)^n a_j = d.
  $
  A monomial occurs in the summand indexed by $I$
  precisely when every negative exponent has its index in $I$. If no exponent
  is negative, the corresponding complex is the ordinary cochain complex of
  the full simplex and contributes one copy of $k$ in degree zero. If the set
  of negative exponents is nonempty but not all indices, this is a shifted
  augmented simplex complex on the nonempty complement, hence is contractible
  (a vertex in that complement gives a contracting homotopy). If every exponent
  is negative, the monomial occurs only on the full intersection, in degree
  $n$, and contributes one copy of $k$ there. Thus degree zero has exactly the
  ordinary degree-$d$ monomials, while top cohomology has exactly the monomials
  with all $a_j<0$. Writing $a_j=-b_j$ gives the stated condition and count.
]

#example("A nonzero class on the projective line")[
  On $upright("P")^1_k$, cover by $U_0=D_+(X_0)$ and $U_1=D_+(X_1)$. For
  $cal(O)(-2)$, the #("\u{010C}")ech cochain group on the overlap has basis the Laurent monomials
  $X_0^a X_1^b$ with $a+b=-2$. Sections from $U_0$ are spanned by those with $b>=0$ (hence $a<=-2$),
  while sections from $U_1$ are spanned by those with $a>=0$ (hence $b<=-2$).
  The sum of their images is spanned by every basis monomial except $X_0^(-1)X_1^(-1)$, so
  $H^1(upright("P")^1_k,cal(O)(-2)) tilde.equiv k$ with this representative.
  In particular, this class is not the difference of sections on the two
  affine charts: it is a genuine cohomological invariant of the line bundle
  $cal(O)(-2)$ on the projective line.
] <ag-extA-ex-cech-p1>

#reference-note[
  The #("\u{010C}")ech comparison proof cites two general inputs: quasicoherent sheaves on
  affine schemes have no positive-degree sheaf cohomology, and a cover with
  acyclic finite intersections computes sheaf cohomology. Stacks Project,
  Cohomology of Schemes, #("\u{00A7}")30.2, tag 01XB, states affine acyclicity for any
  scheme $X$, quasicoherent $cal(O)_X$-module $cal(F)$, and affine open
  $U subset.eq X$. Tag 01XD gives the comparison for any open cover whose
  finite intersections are affine, for any quasicoherent $cal(F)$. Our finite
  affine cover of a quasi-compact separated scheme ensures these hypotheses;
  see also the overview tag 01X8.
  The Laurent-monomial computation is given here; its formula is also recorded
  in Stacks Project, Cohomology of Schemes, #("\u{00A7}")30.8, tags 01XS and 01XT, and is
  developed in Vakil, *The Rising Sea*, 21 October 2025 draft, Chapter 18,
  #("\u{00A7}")#("\u{00A7}")18.1--18.3; in the 29 August 2022 draft,
  the same material is Chapter 19, #("\u{00A7}")#("\u{00A7}")19.1--19.3. Chapters 16--17 of the 2025
  draft provide ample-line-bundle and relative-Proj background. The local copy is
  `textbook/part10/Vakil-Rising-Sea-2025-10-21.pdf`,
  recorded in `textbook/part10/SOURCES.md`; the affine Proj
  construction and projective charts used above are those of
  @ag-extA-thm-proj-scheme and the classical charts in Core Chapter 8.
]

== The Functor of Points <ag-extA-sec-functor>

Classical $k$-valued points $h_X (upright("Spec")(k))$ do not determine a scheme
$X$ (for instance, $upright("Spec")(k[epsilon]/(epsilon^2))$ and
$upright("Spec")(k)$ have the same single $k$-point). Recording maps from every
test $S$-scheme $T$ yields the functor of points $h_X$, which determines $X$ up to
unique isomorphism; see @ag-extA-thm-yoneda.

#recall("Functor of points")[
  Fix a base scheme $S$. Specializing #part-ref(<co2-def-hom-functor>, [Part II's contravariant Hom functor])
  to the category of $S$-schemes assigns to each $S$-scheme $X$ its *functor of points*
  $ h_X (T)="Hom"_S (T,X), $
  with an $S$-morphism $u:T'->T$ acting by precomposition
  $ h_X (T)->h_X (T'), quad phi |-> phi compose u. $
  In the sense of #part-ref(<co2-def-representable>, [Part II's representability definition]),
  $h_X$ is *representable*, represented by $X$: its values record maps to $X$
  from every test scheme over $S$.
]

#recall("Yoneda's lemma for schemes")[
  Specializing #part-ref(<co2-cor-yoneda-contravariant>, [Part II's contravariant Yoneda lemma])
  to representable functors on $S$-schemes (via
  #part-ref(<co2-thm-yoneda-embedding>, [Part II's Yoneda embedding])), for any
  $S$-schemes $X,Y$, natural transformations $h_X -> h_Y$ are in bijection with
  $S$-morphisms $X -> Y$ (sending $eta$ to $eta_X (id_X)$ and $f$ to
  postcomposition $f compose -$). By
  #part-ref(<co2-thm-representing-unique>, [Part II's uniqueness of representing objects]),
  an $S$-scheme is therefore determined up to unique isomorphism by its functor
  of points.
] <ag-extA-thm-yoneda>

#example("Affine and projective test points")[
  If $X=upright("Spec")(B)$ is affine over $S=upright("Spec")(C)$, then for
  a $C$-algebra $A$,
  $ h_X (upright("Spec")(A)) tilde.equiv "Hom"_("C-alg")(B,A). $
  This is the ring-theoretic contravariance of affine schemes expressed as a
  functor. When $S=upright("Spec")(k)$ for a field $k$, evaluating the projective-space
  functor at $T=upright("Spec")(k)$ recovers the classical set
  $h_(P^n_k)(upright("Spec")(k))=P^n (k)$. Evaluating at other $k$-schemes records
  families of projective points, not just the underlying set of $k$-points.
] <ag-extA-ex-functor-points>

#key-idea[
  Fiber products are controlled on affine charts by tensor products; modules
  become quasicoherent sheaves by localization; $upright("Proj")$ glues degree-zero
  localizations; and the functor of points tests a scheme against every
  $S$-scheme. Each construction isolates a distinct hypothesis: affine fiber
  products require no flatness, quasicoherence requires no finite generation,
  $upright("Proj")$ requires excising the irrelevant ideal $S_+$, and #("\u{010C}")ech
  comparison uses a cover whose finite intersections are acyclic for the sheaf. Separatedness is a sufficient
  condition for finite intersections of affine opens to be affine, and hence acyclic for quasicoherent sheaves.
]

#reference-note[
  Fiber products, affine quasicoherent sheaves, and their functoriality are
  treated in the Stacks Project, *Schemes*, Chapter 26, #("\u{00A7}")#("\u{00A7}")7, 15--18, 24, tag
  `01H8` (version `ed88ff78`, compiled 14 July 2026). The $upright("Proj")$ construction,
  quasicoherent sheaves on $upright("Proj")$, and morphisms into projective schemes are in
  *Constructions of Schemes*, Chapter 27, #("\u{00A7}")#("\u{00A7}")8--14, tag `01LE` (same version).
]

== Exercises <ag-extA-sec-exercises>

#exercise("(foundational) Tensor products and affine products")[
  Let $k$ be a field. Use the universal property of tensor products to identify
  the following product with an affine plane:
  $
    upright("Spec")(k[x]) \
    quad times_(upright("Spec")(k)) upright("Spec")(k[y])
  $
  Then write the two projection maps on coordinate rings.
] <ag-extA-ex-foundational>

#exercise("Base change of equations")[
  Let $A=k[x,y]$, $I=(y-x^2)$, and let $A->B$ be a ring map. Describe the ideal
  defining the pullback of $upright("Spec")(A slash I)$ to $upright("Spec")(B)$ and identify the resulting
  affine fiber product.
] <ag-extA-ex-base-change>

#exercise("A sheaf from a module")[
  For $A=k[t]$ and $M=A/(t^2)$, compute $tilde(M)(D(t))$ and
  $tilde(M)(D(1))$. Explain why the first localization is zero while the
  second is $M$.
] <ag-extA-ex-module-sheaf>

#exercise("A chart of Proj")[
  In $upright("Proj")(k[X_0,X_1,X_2])$, identify the affine chart $D_+(X_0)$ and its
  coordinate ring. Give the transition map to $D_+(X_1)$ on their overlap.
] <ag-extA-ex-proj-chart>

#exercise("\u{010C}ech cohomology on the projective line")[
  Cover $upright("P")^1_k = upright("Proj")(k[X_0, X_1])$ by the two standard affine opens $U_0 = D_+ (X_0)$ and
  $U_1 = D_+ (X_1)$, and compare the Laurent-monomial decomposition of @ag-extA-thm-projective-cohomology
  with @ag-extA-ex-cech-p1:
  + For $cal(O)(-1)$, describe which degree-$(-1)$ Laurent monomials $X_0^a X_1^b$ ($a + b = -1$) lie in the
    image of $(S_(X_0))_(-1)$ and which lie in the image of $(S_(X_1))_(-1)$. Conclude that the two images
    together cover every degree-$(-1)$ monomial in $(S_(X_0 X_1))_(-1)$, so
    $H^1 (upright("P")^1_k, cal(O)(-1)) = 0$.
  + Repeat the calculation for $cal(O)(-3)$: list which monomials are killed by the images from $U_0$ and
    $U_1$, and identify the surviving monomials with exponent pairs $(-1, -2)$ and $(-2, -1)$, yielding
    $H^1 (upright("P")^1_k, cal(O)(-3)) tilde.equiv k^2$.
] <ag-extA-ex-cech-p1-calc>

#exercise("Naturality determines a map")[
  Let $eta:h_X->h_Y$ be a natural transformation between functors of points of
  $S$-schemes. Starting from $f=eta_X (id_X)$, prove directly from naturality
  that $eta_T (g)=f compose g$ for every $S$-morphism $g:T->X$. Explain why
  this gives uniqueness of the morphism represented by $eta$ and recovers the
  scheme-theoretic instance of
  #part-ref(<co2-cor-yoneda-contravariant>, [Part II's contravariant Yoneda lemma])\;
  compare @ag-extA-thm-yoneda.
] <ag-extA-ex-yoneda>

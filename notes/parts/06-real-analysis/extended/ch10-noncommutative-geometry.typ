#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, example, exercise, proof, proof-sketch, reference-note

= Noncommutative Geometry, Operator K-Theory, and Cyclic Cohomology <p6-note-noncommutative-geom>

The algebra $C(X)$ remembers a compact space $X$. Noncommutative geometry asks
which of the invariants of $X$ can be defined directly in terms of an algebra,
a representation, and a differential operator. The answer uses three distinct
levels of structure: operator $K$-theory for projections and unitaries in the
$C^*$-completion, metric and volume from a Dirac-type operator, and cyclic
cohomology on a smooth algebra for local formulas. The Fredholm index pairs
the operator and topological data. In particular, an abstract $K$-group alone
does not specify either a metric or an integration functional.

== Operator K-Theory of $C^*$-Algebras <p6-ncg-op-sec-k-theory>
All algebras here are complex, and $*$-homomorphisms need not preserve units.
Continuous functional calculus (#part-ref(<p6-gel-cor-cfc>, [Part VI, Extended Note on Gelfand duality]))
lets us pass from invertible matrices to unitaries and from gapped self-adjoint matrices to projections.
#definition("Stable projections and the Grothendieck group")[
  For unital $A$, put $M_infinity(A) = union.big_n M_n(A)$ via $a |-> op("diag")(a,0)$.
  A projection satisfies $p = p^* = p^2$. Declare $p tilde.op q$ if, in a common matrix
  algebra after zero padding, there is a partial isometry $v$ with $v^*v=p$ and $v v^*=q$.
  The resulting Murray--von Neumann classes form a commutative monoid $V(A)$ under block sum.
  Its group completion $K_0(A)$ consists of formal differences $[p]-[q]$: two pairs $(p,q)$
  and $(p',q')$ agree exactly when $p plus.o q' plus.o r tilde.op p' plus.o q plus.o r$ for some
  projection $r$. The extra summand permits cancellation in the group without assuming it in the monoid.
] <p6-ncg-op-def-kzero>

#definition("Stable unitaries and unitization")[
  For unital $A$, $K_1(A)$ is the direct limit of the norm-path component groups
  $pi_0(U(M_n(A)))$ under $u |-> op("diag")(u,1)$. Its addition is block sum: after padding,
  a scalar block rotation connects $op("diag")(1,v)$ to $op("diag")(v,1)$, so $op("diag")(u,v)$ and
  $op("diag")(u v,1)$ represent the same class. Polar decomposition retracts the invertibles onto unitaries.
  For nonunital $A$, let $A^+=A plus.o CC$ as a vector space, with adjoined unit $(0,1)$
  and scalar quotient $epsilon(a,lambda)=lambda$. Set $K_i(A)=ker K_i(epsilon)$ for $i=0,1$.
  Thus a difference of projections must have scalar image of net rank zero; in degree one
  $K_1(CC)=0$, and one can take representatives with scalar image $1$ by multiplying by
  the inverse scalar unitary. The kernel convention also recovers the unital definitions if
  a new unit is adjoined even when $A$ has one: $(a,lambda) |-> (a+lambda 1_A,lambda)$
  identifies the resulting algebra with the direct product $A times CC$.
] <p6-ncg-op-def-kone>

For a unital $C^*$-algebra the algebraic and operator $K_0$ agree: replace
idempotents by orthogonal projections onto their ranges, and use polar
decomposition to convert each isomorphism of projective modules into a
partial isometry. In degree one the comparison is different. The map from
algebraic $K_1$, the stable general linear group modulo elementary matrices,
onto operator $K_1$ exists because each elementary matrix is joined to $1$
by a norm-continuous path. It need not be injective: over $CC$ the former
is $CC^times$ by determinant, while the latter is zero by path connectedness.

#theorem("Serre--Swan for compact Hausdorff spaces")[
  For compact Hausdorff $X$, the section functor $E |-> Gamma(X,E)$ gives an equivalence
  between finite-rank complex vector bundles and finitely generated projective $C(X)$-modules,
  where $C(X)$ denotes continuous complex-valued functions. In particular,
  $K_0(C(X)) tilde.equiv K^0(X)$ naturally, with $[p]$ corresponding to the range bundle of $p$.
] <p6-ncg-op-thm-serre-swan>
#proof[
  Choose a finite trivializing cover of $E$ with subordinate partition of unity $(rho_i)$.
  Multiply local coordinate vectors by $sqrt(rho_i)$, extend by zero, and stack the vectors.
  The resulting bundle map $j:E -> X times CC^N$ is injective on fibers since some $rho_i(x)>0$.
  In a local frame it has a continuous full-column-rank matrix $J$; the formula
  $J(J^*J)^(-1)J^*$ gives the orthogonal projection onto its image, independent of frame.
  Thus its sections identify with $p C(X)^N$, a summand of a finite free module.

  Conversely, a finitely generated projective module is the image of an idempotent
  matrix $e$ over $C(X)$. The continuous integer-valued function $op("tr")(e(x))$ is its locally
  constant rank. Columns spanning at a point stay independent nearby and hence frame
  the range bundle there; its sections are exactly $e C(X)^N$. The orthogonal projection
  onto that bundle is continuous by the same local formula. Any module map between
  two such summands extends to a map of free modules by precomposing with the source
  projection and postcomposing with the target inclusion. Its matrix restricts fiberwise
  to a bundle map. This restriction is unique because the projected standard sections
  span each fiber, and a bundle map conversely induces a module map on sections.

  A partial isometry restricts to an isometric bundle isomorphism between its ranges.
  Conversely, a bundle isomorphism $T$ between projected ranges has a continuous polar
  isometry $T(T^*T)^(-1/2)$ on the source range, extended by zero on its complement;
  after zero padding this is the required partial isometry. The monoids thus agree,
  and completion gives the stated isomorphism, natural under pullback.
] <p6-ncg-op-proof-serre-swan>

#theorem("Bott periodicity and the six-term exact sequence")[
  Write $S A=C_0(RR,A)$. Naturally in $A$, $K_i(S A) tilde.equiv K_(i+1)(A)$ and
  $K_i(S^2 A) tilde.equiv K_i(A)$, with subscripts modulo two. For a short exact
  sequence $0 -> I -> A -> B -> 0$ of $C^*$-algebras there is a cyclic exact sequence
  $ K_0(I) -> K_0(A) -> K_0(B) arrow.r^(partial_0) K_1(I) $
  $ quad arrow.r K_1(A) -> K_1(B) arrow.r^(partial_1) K_0(I). $
  The unmarked arrows are induced by the inclusion and quotient. If the quotient
  has a $*$-homomorphic section, both boundary maps vanish and
  $K_i(A) tilde.equiv K_i(I) plus.o K_i(B)$ via the inclusion and this section.
] <p6-ncg-op-thm-exactness>
#proof-sketch[
  We use operator Bott periodicity and six-term exactness as cited theorems
  (Blackadar). The Bott map multiplies by the reduced complex Bott class
  in $K_0(C_0(RR^2))$; see
  #part-ref(<p5-kcd-thm-bott>, [Part V, Bott periodicity]) for the commutative case.
  Applying the six-term theorem to the cone extension
  $0 -> S A -> C_0([0,1),A) -> A -> 0$ (evaluation at zero) gives the
  one-suspension shift, since the cone contracts. The even boundary uses
  $exp(2 pi i h)$ for a self-adjoint lift of a quotient projection, and the
  odd boundary is the index map, a difference of projection classes in the ideal group.
  For a split quotient, the induced maps onto $K_i(B)$ already have right inverses;
  exactness then kills the boundaries and gives the direct sum.
] <p6-ncg-op-sketch-exactness>

#example("Irrational rotation algebra")[
  For irrational $0<theta<1$, let $A_theta$ be universal on unitaries $U,V$ with
  $V U V^* = exp(2 pi i theta) U$. It is $C(S^1) times.r_alpha ZZ$, where the
  generator acts on the coordinate function by $alpha(z)=exp(2 pi i theta)z$.
  This rotation is homotopic to the identity, so $1-alpha_*=0$ on $K_0$ and $K_1$.
  The Pimsner--Voiculescu exact sequence for crossed products by $ZZ$ gives
  $0 -> ZZ -> K_i(A_theta) -> ZZ -> 0$ in each degree; the last $ZZ$ is free, so
  both groups are $ZZ^2$. The circle groups are generated by the trivial line
  and the coordinate unitary, respectively. The canonical trace $tau$ takes
  the coefficient of $U^0 V^0$ on Laurent polynomials. Its map on $K_0$ uses
  $tau times.o op("Tr")_n$ with the *unnormalized* matrix trace. The trace
  range is $ZZ+theta ZZ$: Rieffel constructs a projection $p_theta$ with
  $tau(p_theta)=theta$ (Theorem 1 and Section 1.1); the upper bound uses
  the separate #link("https://www.mathjournals.org/jot/1980-004-002/1980-004-002-003.html")[Pimsner--Voiculescu AF embedding].
  These values of $[1]$ and $[p_theta]$ are not encoded by the abstract group $ZZ^2$.
] <p6-ncg-op-ex-rotation>

#exercise("Rank and winding in matrix-valued functions")[
  For $r>=1$, compute $K_0(M_r(CC))$ by rank and identify the class of its unit.
  For $A=C(S^1)$, show that determinant winding is unchanged by stabilization and
  norm homotopy. Deduce that the class of $op("diag")(z,1)$ has infinite order in $K_1(A)$.
] <p6-ncg-op-exr-rank-winding>


== Spectral Triples, Metric, and Integration <p6-ncg-op-sec-spectral>
#definition("Complex and real spectral triples")[
  A unital spectral triple $(cal(A),H,D)$ has a dense unital $*$-subalgebra
  $cal(A) subset.eq A$ of a $C^*$-algebra represented faithfully and unitally on $H$,
  and a densely defined self-adjoint $D$ with compact resolvent. For every $a$ in
  $cal(A)$, $a$ preserves $op("dom")(D)$ and $[D,a]$ there extends to a bounded operator.
  An even triple includes a self-adjoint unitary $gamma$ commuting with $cal(A)$
  and anticommuting with $D$ on its invariant domain; an odd triple has no grading.

  A real structure is an antiunitary $J$ preserving $op("dom")(D)$ with
  $J^2=epsilon$, $J D=epsilon' D J$, and, in even degree, $J gamma=epsilon'' gamma J$.
  The order-zero and order-one axioms are $[a,b^op]=[[D,a],b^op]=0$ for all
  $a,b in cal(A)$, where $b^op=J b^* J^(-1)$ is the right (opposite-algebra) action.
  The usual Riemannian KO sign convention is the following; n/a means no grading.
  $ mat(n mod 8, 0,1,2,3,4,5,6,7;
      epsilon, +,+,-,-,-,-,+,+;
      epsilon', +,-,+,+,+,-,+,+;
      epsilon'', +,"n/a",-,"n/a",+,"n/a",-,"n/a") $
] <p6-ncg-op-def-triple>

#example("The Riemannian spin Dirac triple")[
  Let $M$ be a closed connected Riemannian spin manifold of dimension $n>=1$.
  Take $(C^infinity(M),L^2(M,S),D)$ with the complex spinor bundle $S$, multiplication
  action, and spin Dirac operator (#part-ref(<dg-extD-sec-dirac>, [Part IX, spin connection and Dirac operator])).
  Elliptic self-adjointness gives domain $H^1(M,S)$, and the Rellich compact embedding
  gives compact resolvent. In even dimension use spinor chirality, and for the real
  structure use spinor charge conjugation of KO degree $n$ modulo eight.
  The Leibniz rule gives $[D,f]=c(d f)$, where $c$ is skew-adjoint Clifford
  multiplication on real covectors and $c(xi)^*c(xi)=|xi|^2$.
] <p6-ncg-op-ex-spin>

#theorem("Connes distance on a closed spin manifold")[
  For the spin Dirac triple, the metric on the evaluation states is the geodesic metric:
  $ d_g(x,y) = sup{ |f(x)-f(y)| : f in C^infinity(M,RR), norm([D,f]) <= 1 }. $
  On general state spaces the same supremum over self-adjoint algebra elements
  defines an extended distance, which need not be finite.
] <p6-ncg-op-thm-distance>
#proof[
  Clifford multiplication shows $norm([D,f])=sup_M |d f|$: the norm of a
  continuous bundle multiplication operator is the supremum of its fiber norms.
  Integrating $d f$ along piecewise smooth paths gives the upper bound $d_g(x,y)$.
  For the reverse, set $h(z)=d_g(z,y)$, which is $1$-Lipschitz but not necessarily smooth.

  Fix $eta>0$. Choose finitely many small convex coordinate balls with Euclidean
  and Riemannian tangent norms differing by factors at most $1+eta$ in either
  direction, and a smooth partition $(chi_j)$ with supports compactly inside them.
  Straight segments show that $h$ in each ball is Euclidean $(1+eta)$-Lipschitz.
  Convolve in coordinates on neighborhoods of the supports with a nonnegative
  smooth unit-mass kernel of sufficiently small radius. The local results $h_j$
  satisfy $|h_j-h|<=delta$ there for any chosen $delta>0$; difference quotients
  under the integral give Euclidean derivative norm at most $1+eta$, hence
  $|d h_j| <= (1+eta)^2$ in the Riemannian norm.

  Put $g=sum_j chi_j h_j$. Then $norm(g-h)_infinity<=delta$, and since
  $sum_j d chi_j=0$, $d g=sum_j chi_j d h_j+sum_j (h_j-h)d chi_j$. Thus
  $|d g| <= (1+eta)^2+delta C$, where $C=sum_j norm(d chi_j)_infinity$ is finite.
  After fixing the charts take $delta<=eta/(1+C)$. The smooth function
  $g / ((1+eta)^2+eta)$ is admissible and its difference at $x,y$ tends to
  $h(x)-h(y)=d_g(x,y)$ as $eta$ tends to zero. This proves equality.
] <p6-ncg-op-proof-distance>

#definition("Dixmier trace")[
  For positive compact $T$ write $mu_k(T)$ for its singular values in decreasing
  order, starting at $k=1$. Use $cal(L)^(1,infinity)$ for the ideal defined by
  boundedness of $s_N(T) = (sum_(k=1)^N mu_k(T)) / log(1+N)$ (also for nonpositive $T$).
  A Dixmier trace $op("Tr")_omega$ takes the generalized limit $omega(s(T))$
  on positive operators, with $omega$ a dilation-invariant generalized limit,
  and extends linearly to the ideal. It vanishes on trace-class operators.
  If $s_N(T)$ converges, its ordinary limit is the common Dixmier trace value.
] <p6-ncg-op-def-dixmier>

#theorem("Connes trace theorem, classical form")[
  For a positive classical pseudodifferential operator $P$ of order $-n$ on a
  Hermitian bundle over a closed $n$-manifold, $n>=1$, its Dixmier trace equals
  $1/n$ times its Wodzicki residue, independent of $omega$. In the spin example,
  for $f in C^infinity(M)$,
  $ op("Tr")_omega(f(1+D^2)^(-n/2))
    = frac(2^floor(n/2) op("Vol")(S^(n-1)), n(2 pi)^n) integral_M f dif op("vol")_g. $
] <p6-ncg-op-thm-trace>
#proof-sketch[
  The landmark trace theorem identifies logarithmic spectral growth with the
  integral of the trace of the homogeneous symbol of degree $-n$ on the unit
  cosphere, with residue normalization $(2 pi)^(-n)$. Complex powers of the
  positive elliptic operator $1+D^2$ give principal symbol $|xi|^(-n) 1_S$
  for its power $-n/2$. Taking the fiber trace of $f |xi|^(-n) 1_S$ and integrating
  the unit sphere yields the displayed constant. For globally nonnegative $f$ one
  can apply the positive theorem to $Q f Q$ with $Q=(1+D^2)^(-n/4)$:
  the difference from $f Q^2$ is $[Q,f]Q$ of order $-n-1$, hence trace class.
  Every smooth complex $f$ is a linear combination of nonnegative smooth functions.
] <p6-ncg-op-sketch-trace>

#exercise("Dixmier trace on the periodic spin circle")[
  On the unit circle, with angle $t$ of period $2 pi$, let $D=-i dif/dif t$
  on periodic spinors. Using the Fourier
  eigenvalues $k in ZZ$, prove that the logarithmic means of $(1+D^2)^(-1/2)$
  tend to $2$ and check the constant in the trace theorem for $f=1$.
] <p6-ncg-op-exr-circle-trace>

#reference-note[
  K-theory: Blackadar, *K-Theory for Operator Algebras*, 2nd ed., MSRI Publ. 5, Cambridge, 1998;
  Swan, *Vector bundles and projective modules*, Trans. Amer. Math. Soc. 105 (1962), 264--277;
  Pimsner--Voiculescu, *Exact sequences for K-groups and Ext-groups of certain cross-product
  $C^*$-algebras*, J. Operator Theory 4 (1980), 93--118; Rieffel, #emph[$C^*$-algebras associated with
  irrational rotations], Pacific J. Math. 93 (1981), 415--429.
  Spectral geometry: Connes, *Noncommutative Geometry*, Academic Press, 1994, Ch. VI;
  *Noncommutative geometry and reality*, J. Math. Phys. 36 (1995), 6194--6231;
  *The action functional in non-commutative geometry*, Comm. Math. Phys. 117 (1988), 673--683.
] <p6-ncg-op-ref-sources>

== Hochschild and Cyclic Cohomology <p6-ncg-ci-sec-cyclic>

#definition("Scalar cochains and the mixed complex")[
  Let $A$ be a unital complex algebra, $A_0 = A / CC 1$, and write $(a_0,...,a_n)$
  for the associated pure tensor in $C_n = A times.o A_0^(times.o n)$.
  Put $C^n = (C_n)^*$ and set negative degrees to zero. For a unital Frechet algebra
  use completed projective tensor products and the continuous dual throughout instead.
  Thus cochains are scalar multilinear forms vanishing if a slot $j >= 1$ is $1$;
  Hochschild cohomology here has coefficients in the dual bimodule, not in $A$.
  On chains set $b: C_n -> C_(n-1)$ and $B: C_n -> C_(n+1)$ by
  $ b(a_0,...,a_n) = sum_(j=0)^(n-1) (-1)^j (a_0,...,a_j a_(j+1),...,a_n)
       + (-1)^n (a_n a_0,a_1,...,a_(n-1)) quad (n >= 1), $
  $ B(a_0,...,a_n) = sum_(j=0)^n (-1)^(n j) (1,a_j,...,a_n,a_0,...,a_(j-1)). $
  The same letters on cochains denote transposes, of degrees $+1$ and $-1$.
  Write $HH^n(A) = H^n(C^bullet,b)$. On *unnormalized* scalar cochains a cyclic
  cochain satisfies $phi(a_0,...,a_n) = (-1)^n phi(a_n,a_0,...,a_(n-1))$.
] <p6-ncg-ci-def-mixed>
#proposition("Mixed-complex identities")[$b^2 = B^2 = b B + B b = 0$.] <p6-ncg-ci-prop-mixed>
#proof[
  On unnormalized chains let $t_n$ be signed rotation by one slot, $N_n = sum_(j=0)^n t_n^j$,
  $b'$ omit the last face of $b$, and $s_n(a_0,...,a_n) = (1,a_0,...,a_n)$.
  The face identities $d_i d_j = d_(j-1) d_i$ for $i < j$ follow from associativity
  (including the cyclic last face), so opposite signs cancel in $b^2$. Rotating the
  products in the faces gives $b (1-t) = (1-t)b'$ and $b' N = N b$ with degrees understood:
  the product across the cyclic cut is the last face of $b$, and all other products
  match the consecutive products of $b'$. Inserting $1$ gives $b's + s b' = 1$ directly.
  Thus for $B = (1-t)s N$ the square vanishes by $N(1-t)=0$, and
  $ b B + B b = (1-t)(b's + s b')N = (1-t)N = 0. $
  The subspace generated by tensors with a unit in a slot $j >= 1$ is preserved by $b$
  (the two faces removing that unit cancel) and $B$ (every original slot becomes barred
  in $s N$, and $t s N$ has a unit in a barred slot). The quotient removes $t s N$ and
  gives the displayed normalized formula. Transposing gives the cochain identities.
] <p6-ncg-ci-proof-mixed>
#definition("Cyclic and periodic totalizations")[
  Put $C C^n = C^n plus.o C^(n-2) plus.o dots$ for $n >= 0$, with differential
  $d = b + B$: the component in degree $q$ is $b phi_(q-1) + B phi_(q+1)$,
  taking absent components as zero. Define $H C^n(A) = H^n(C C^bullet,d)$.
  Over $CC$ this also agrees with the cohomology of unnormalized cyclic cochains
  with differential $b$: in the cyclic bicomplex the horizontal sequence alternating
  $1-t$ and $N$ is exact except for the invariants at its left edge (average by $N_n/(n+1)$).
  The other computation contracts the $b'$ columns by $s$ and gives the mixed totalization;
  unit degeneracies contract by the usual simplicial normalization.
  For $i=0,1$ define $H P^i(A) = op("colim")_(r >= 0) (H C^(i+2r)(A),S)$,
  with the periodicity map $S$ below. The parity complex has *finite-support* sequences
  of cochains with $d=b+B$; its cohomology is the stated colimit by exactness of filtered
  colimits of vector spaces. No completion in cyclic degree is intended.
] <p6-ncg-ci-def-periodic>
#theorem("Cohomological SBI sequence")[
  There is an exact sequence
  $ dots -> H C^(n-2)(A) attach(arrow.r,t:S) H C^n(A) attach(arrow.r,t:I) H H^n(A)
     attach(arrow.r,t:B) H C^(n-1)(A) attach(arrow.r,t:S) H C^(n+1)(A) -> dots . $
] <p6-ncg-ci-thm-sbi>
#proof[
  In degree $n$, insert an initial zero for $S:C C^(n-2) -> C C^n$ and take the
  top component for $I:C C^n -> C^n$. Both commute with the differentials and
  $0 -> C C^(bullet-2) -> C C^bullet -> (C^bullet,b) -> 0$ is exact componentwise.
  If $b phi=0$, lift $phi$ by $(phi,0,...)$; its differential is $(0,B phi,0,...)$.
  The connecting map is $[phi] |-> [(B phi,0,...)]$, in degree $n-1$.
  Changing the lift adds a coboundary after applying $S^(-1)$; changing $phi$ by a
  coboundary can be lifted by adding a differential and leaves the class unchanged.
  A total cocycle whose top component is exact can have that component removed by
  subtracting a lifted coboundary, so its class lies in $op("im") S$. A closed top
  component lifts to a total cocycle exactly when its connecting class is zero, since
  one can then correct the lift by an element of $op("im") S$. Finally, if $S eta = d xi$
  for a cocycle $eta$, then $I xi$ is closed and its connecting class is $[eta]$;
  conversely each connecting class becomes a coboundary under $S$. This proves exactness.
] <p6-ncg-ci-proof-sbi>
#theorem("Topological HKR and de Rham currents")[
  Let $M$ be a closed smooth manifold and $A=C^infinity(M;CC)$ carry its smooth topology.
  The continuous chain HKR map is
  $ h_n(a_0,...,a_n) = (1/n!) a_0 dif a_1 and dots.c and dif a_n. $
  It compares $(C_*,b,B)$ with $(Omega^*(M;CC),0,dif)$, giving
  $ H H_n^"cont"(A) tilde.equiv Omega^n(M;CC), $
  $ H H^n_"cont"(A) tilde.equiv Omega^n(M;CC)', $
  $ H P^i_"cont"(A) tilde.equiv plus.o.big_(n equiv i "mod" 2) H_n^"dR"(M;CC). $
  Here a current of degree $n$ is a continuous functional on smooth $n$-forms
  with boundary $partial T(omega)=T(dif omega)$; see #part-ref(<dg-ch07>, [Part IX, de Rham cohomology]).
] <p6-ncg-ci-thm-hkr>
#proof-sketch[
  Leibniz gives $h b=0$; moving each cyclic permutation of differentials back into
  order gives $h B = dif h$, including the factor of $n+1$ canceled by $(n+1)!$.
  The smooth HKR comparison uses continuous resolutions of the diagonal in $M times M$.
  Locally the Koszul resolution on differences of coordinates contracts by integration
  along radial segments; on the diagonal its differential vanishes and its generators
  identify with coordinate $1$-forms. Connes (1985), Lemmas 43--45 and
  Theorem 46 establish the continuous comparison with the completed bar
  resolution, also on the continuous-dual complexes; a chain quasi-isomorphism
  alone would not justify dualization. Finite totalizations follow via SBI.
  In the periodic colimit the current complex is bounded in form degree,
  giving the stated de Rham homology groups in each parity.
] <p6-ncg-ci-sketch-hkr>

#exercise("The smooth circle cocycle")[
  On $C^infinity(S^1;CC)$ put $phi(f,g)=(2 pi i)^(-1) integral_(S^1) f dif g$ with
  positive orientation. Verify directly that it is cyclic and $b phi=B phi=0$.
  Identify its current under HKR and evaluate $phi(z^(-1),z)$ for $z(e^(i theta))=e^(i theta)$.
] <p6-ncg-ci-ex-circle-cocycle>


== Fredholm Pairing, Local Index, and Spectral Action <p6-ncg-ci-sec-index>
#definition("Bounded Fredholm modules and their index pairings")[
  Use a unital star representation of $A$ on $H$ and a bounded self-adjoint $F$
  with $F^2-1$ and all $[F,a]$ compact. In even parity a grading $gamma$ commutes
  with $A$ and anticommutes with $F$; in odd parity there is no grading. Amplify
  the representation and $F$ entrywise on matrices. For a projection $e$ the even pairing is
  $ op("ind")(e F^+ e : e H^+ -> e H^-). $
  For a unitary $u$ the odd pairing is $op("ind")(P u P : P H -> P H)$, with
  $P$ the positive spectral projection of $F$ (either choice at zero works, since the
  kernel is finite and the index is unchanged by this finite-dimensional change).
  The sign is kernel dimension minus cokernel dimension. Pairings on differences of
  projections use subtraction; compare #part-ref(<p9-ih-sec-index>, [Part IX, the elliptic index]).
] <p6-ncg-ci-def-fredholm>
#proposition("The index descends to stabilized homotopy classes")[
  Both compressions above are Fredholm. Their indices are unchanged along norm-continuous
  paths of projections or unitaries and along norm-continuous paths of Fredholm-module
  operators on a fixed represented (graded in even parity) Hilbert space.
] <p6-ncg-ci-prop-index-homotopy>
#proof[
  Modulo compact operators the respective inverse compressions are $e F^- e$ and
  $P u^* P$: the idempotents commute with the operators in the quotient, and $F^2=1$
  there. Atkinson's theorem gives Fredholmness. For varying even projections locally
  identify their ranges with a fixed range: for projections $p,q$ with $||p-q||<1$,
  $q p+(1-q)(1-p)$ differs from the identity in norm by $||q-p||$ and intertwines
  $p,q$. In the odd case on the full space use $1+Q(u-1)Q$, $Q=(1+F)/2$; it is a
  norm-continuous compact perturbation of $P u P plus.o 1_(P^perp H)$ since $Q-P$ is compact.
  For a Fredholm operator on fixed spaces, split off its finite kernel and cokernel.
  The remaining block is invertible and stays so for sufficiently small perturbations
  by the Neumann series. Block elimination reduces the index to that of a map between
  the original finite-dimensional kernel and cokernel, hence it is locally constant.
  Compact perturbations preserve the index by the straight-line Fredholm path.
  If $v^*v=e$ and $v v^*=q$, then $v$ intertwines the gradings and maps
  $e H^plus.minus$ unitarily onto $q H^plus.minus$. The conjugate $v(e F e)v^*$
  differs from $q F q$ by $v[F,v^*]q$, which is compact. Thus the even
  pairing respects stable Murray--von Neumann equivalence. Direct sums add
  indices, so it descends to the Grothendieck group without cancellation.
  Odd stabilization adds an identity compression of index zero.
] <p6-ncg-ci-proof-index-homotopy>
#theorem("Chern--Connes pairing")[
  For a finitely summable module (commutators and $F^2-1$ in a fixed Schatten ideal
  of finite exponent), the periodic character $op("Ch")(F)$ evaluates on the normalized
  cyclic Chern chain of a projection or unitary to give its respective index above.
  The chain components for $e$ are $op("tr")_"mat"(e)$ and, for $j>=1$,
  $ (-1)^j (2j)!/j! op("tr")_"mat"(e-1/2,e,...,e) quad (2j+1 "slots"). $
  Those for $u$ are $(-1)^j j! op("tr")_"mat"(u^(-1),u,...,u^(-1),u)$ in degree $2j+1$.
  The tensor matrix trace contracts a cyclic loop of matrix indices; evaluate by
  summing against a finite-support cochain. For continuous versions require
  continuity in the corresponding trace-ideal seminorms. The operator index
  uses only compactness and applies to matrices over the $C^*$-completion,
  while the cyclic cocycle is evaluated on smooth representatives. When the
  smooth algebra is dense and closed under matrix holomorphic functional
  calculus, its comparison with the completion gives representatives of
  every $K$-class. Without this, the cyclic formula here is for smooth classes.
] <p6-ncg-ci-thm-chern-pairing>
#proof-sketch[
  The projection and inverse relations give the chain recursions $b c_(k+2)=-B c_k$.
  The periodic trace character uses the relative doubling construction for
  an involution modulo compacts (Connes 1985); the auxiliary representation
  need not be unital. Replacing a general even module by a unital involutive
  one would incorrectly force index zero on the unit. The trace character and
  its transgression give the difference of finite defect dimensions. In odd
  parity the index is $op("Tr")((u P u^*-P)^(2j+1))$ for
  large $j$, since all nonextremal eigenvalues of the difference of projections pair off.
] <p6-ncg-ci-sketch-chern-pairing>
#theorem("Connes--Moscovici: even simple-spectrum residue formula")[
  Take an invertible even spectral triple regular for $delta(T)=[|D|,T]$:
  $A$ and $[D,A]$ belong to every $op("Dom")(delta^k)$. Suppose $|D|^(-s)$ is trace
  class for real $s>p$. For each $T$ in the algebra generated by $delta^k(A)$,
  $delta^k([D,A])$, and $gamma$, suppose $op("Tr")(T |D|^(-z))$ extends
  meromorphically to $CC$, with only simple poles in a common discrete set.
  Write $T^([k])=op("ad")(D^2)^k(T)$ and
  $K=k_1+...+k_{2m}$. With $op("Res")$ taken at $z=0$, the local cochain is
  $ phi_0(a)=op("Res") Gamma(z) op("Tr")(gamma a |D|^(-2z)), $
  $ phi_(2m)(a_0,...,a_(2m)) = sum_(k_1,...,k_(2m)>=0) c_(m,k) op("Res") Z_(m,k)(z), $
  $ Z_(m,k)(z) = op("Tr")(gamma a_0 [D,a_1]^([k_1]) dots.c [D,a_(2m)]^([k_(2m)])
       |D|^(-2(z+m+K))), $
  $ c_(m,k) = ((-1)^K Gamma(m+K)) / (product_(r=1)^(2m) k_r! (k_1+...+k_r+r))
       quad (m>=1). $
  Here the product includes both factors for each $r$. Terms with $2m+K>p$ vanish
  by order estimates. This finite $(b,B)$-cocycle represents $op("Ch")(D |D|^(-1))$
  and its matrix extension pairs with $e$ by the index formula above.
] <p6-ncg-ci-thm-local-index>
#proof-sketch[
  Use the resolvent-simplex expansion and transgression in Higson,
  Theorem 5.20 and Remark 5.22 (with the expansion of Lemma 3.28).
  Commuting resolvents past bounded factors introduces iterates of
  $op("ad")(D^2)$; the simplex integrals give the displayed denominators.
  The meromorphic transgression compares the resulting residue cocycle to
  the bounded Chern character. This route needs no vertical zeta growth bound.
  For the cutoff of the sum, $[|D|^2,b]=2delta(b)|D|+delta^2(b)$ expresses
  the numerator as a finite sum of $b_l |D|^l$ with $l<=K$. When $2m+K>p$
  each shifted zeta function is holomorphic at zero, so these residues vanish.
] <p6-ncg-ci-sketch-local-index>
#theorem("Spectral action of a smooth cutoff")[
  Let $D$ be a fixed self-adjoint first-order Dirac-type operator on a closed
  Riemannian $d$-manifold, and let $f$ be a fixed even smooth compactly supported
  function on $RR$. Put $g(x)=f(sqrt(x))$ for $x>=0$; evenness makes $g$ smooth at $0$.
  If $op("Tr")(e^(-t D^2)) tilde.op sum_(j>=0) a_(2j) t^(j-d/2)$ as $t -> 0^+$,
  then as $Lambda -> +infinity$, with $f,D$ fixed,
  $ op("Tr") f(D/Lambda) tilde.op sum_(j>=0) Lambda^(d-2j) a_(2j) G(d/2-j), $
  $ G(s) = 1/Gamma(s) integral_0^infinity g(x) x^(s-1) dif x quad (Re(s)>0), $
  continued by subtracting the Taylor jet at zero. In particular $G(-r)=(-1)^r g^((r))(0)$
  for integers $r>=0$. This is an asymptotic expansion, not an equality or a sharp-cutoff
  counting law; compact resolvent alone does not imply this local power expansion.
] <p6-ncg-ci-thm-action>
#proof-sketch[
  Elliptic smooth functional calculus gives the trace expansion for $g(D^2/Lambda^2)$.
  Mellin transformation identifies each coefficient: the heat trace term of exponent
  $-s$ gives the corresponding zeta residue after division by $Gamma(s)$, and Taylor
  subtraction gives the contributions at nonpositive integers. Isolating the kernel in
  the zeta function adds $g(0) dim ker D$ back, so $a_(2j)$ are the full heat coefficients.
] <p6-ncg-ci-sketch-action>

#exercise("The sign of the Hardy compression")[
  Represent $C^infinity(S^1;CC)$ by multiplication on $L^2(S^1)$ and project by $P$
  onto Fourier modes $n>=0$. For an integer $k$, compute kernel and cokernel of
  $P z^k P$ and compare its index with $-phi(z^(-k),z^k)$ from
  @p6-ncg-ci-ex-circle-cocycle.
] <p6-ncg-ci-ex-hardy-index>
#reference-note[
  Mixed complexes and SBI: J.-L. Loday, *Cyclic Homology*, 2nd ed., Springer,
  Grundlehren 301 (1998), Chs. 2 and 5. Smooth HKR, currents, and the character:
  A. Connes, "Non-commutative differential geometry," Publ. Math. IHES 62 (1985),
  41--144, DOI 10.1007/BF02698807. Residue formula: A. Connes and H. Moscovici,
  "The local index formula in noncommutative geometry," GAFA 5 (1995), 174--243,
  DOI 10.1007/BF01895667. For the resolvent proof see N. Higson,
  #link("https://higson.ca/uploads/1/2/1/4/121496570/higson_-_2004_-_the_local_index_formula_in_noncommutative_geometry.pdf")[*The local index formula in noncommutative geometry*].
  Spectral action and heat moments: A. H. Chamseddine and
  A. Connes, "The spectral action principle," Commun. Math. Phys. 186 (1997),
  731--750, Sec. 2, DOI 10.1007/s002200050126, arXiv:hep-th/9606001.
] <p6-ncg-ci-ref-sources>

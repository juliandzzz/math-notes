#import "/notes/common/template.typ": (
  definition, example, exercise, lemma, proof, proof-sketch, proposition,
  reference-note, remark, theorem,
)

= Relativistic geometry and spinors <dg-extD>

Relaxing positive definiteness of a metric to nondegeneracy of Lorentzian
signature $(-,+,+,+)$ preserves the connection and Levi-Civita formalism of @dg-ch03 and @dg-ch04 (along with the curvature conventions of @dg-ch05) while
replacing positive distances with causal cones and introducing a mod-two
$w_2$-obstruction to lifting orthonormal frame bundles to spinor bundles. Unless
a statement says otherwise, manifolds are
finite-dimensional, Hausdorff, second-countable, smooth, and without boundary,
as in the Part IX notation. A spacetime here is a connected smooth
four-manifold with a smooth Lorentzian metric. Global causal assumptions such
as time orientation and global hyperbolicity are always stated separately;
they do not follow from the pointwise signature of the metric.

== Signature, metric, and geodesics <dg-extD-sec-metric>

#remark(
  "Conventions before use",
)[We use the fixed Minkowski signature $(-,+,+,+)$ and units $c=1$. Thus the standard flat metric is
$
  eta = -(dif x^0)^2 + (dif x^1)^2 + (dif x^2)^2 + (dif x^3)^2,
$
with $x^0=t$. For a Clifford algebra we use $v dot w + w dot v = -2 g(v,w) 1$; in particular, Clifford multiplication squares to minus the metric norm. Some physics references use the opposite Clifford sign. Curvature retains the Part IX convention from @dg-ch05 (@dg-def-riemann-curvature):
$
  R(X,Y)Z = nabla_X nabla_Y Z - nabla_Y nabla_X Z - nabla_([X,Y]) Z.
$
]

#definition("Pseudo-Riemannian and Lorentzian metric")[
  A pseudo-Riemannian metric on $M$ is a smooth symmetric section
  $g in Gamma(op("Sym")^2 T^* M)$ such that each $g_p$ is nondegenerate. Its signature is
  constant on each connected component; the index is the number of negative
  squares in an orthogonal diagonalization. A Lorentzian metric has index one.
  In dimension four we use the signature $(-,+,+,+)$. A spacetime is a
  connected Lorentzian four-manifold; a time orientation, when specified,
  makes it a time-oriented spacetime.
] <dg-extD-def-lorentzian>

Compared with @dg-def-riemannian-metric, nondegeneracy replaces positive
definiteness, permitting negative-norm and null directions while keeping $g_p$
invertible. At each point, Sylvester's law of inertia gives a basis in which the metric is
$op("diag")(-1, +1, ..., +1)$; choosing a smooth local timelike vector field and
orthonormalizing its positive-definite orthogonal complement yields a local
smooth orthonormal frame, which neither guarantees a global frame (the bundle
triviality obstruction of @dg-ch03) nor implies vanishing curvature.

#theorem("Levi-Civita connection for a nondegenerate metric")[
Every smooth pseudo-Riemannian manifold $(M,g)$ has a unique torsion-free,
metric-compatible connection. In any coordinate chart its Christoffel
symbols are
$ Gamma^k_(i j) = 1/2 g^(k ell)(partial_i g_(j ell) + partial_j g_(i ell) - partial_ell g_(i j)). $
] <dg-extD-thm-pseudoriemannian-lc>

#proof[
  Apply the metric-compatibility identities to $X g(Y,Z)$, $Y g(Z,X)$, and
  $Z g(X,Y)$, combine them with signs $+, +, -$, and use zero torsion to replace
  $nabla_X Y - nabla_Y X$ by $[X,Y]$. The result is the Koszul formula
  
  $
    2 g(nabla_X Y,Z)
      &= X g(Y,Z) + Y g(Z,X) - Z g(X,Y) \
      &quad - g(X,[Y,Z]) + g(Y,[Z,X]) \
      &quad + g(Z,[X,Y]).
  $
  Nondegeneracy, not positive definiteness, says that this formula determines
  $nabla_X Y$ uniquely for every test field $Z$. Conversely, define $nabla_X Y$ by
  this formula. The bracket identities
  $[f X, Y] = f [X,Y] - Y(f) X$ and $[X, f Y] = f [X,Y] + X(f) Y$ show that it is linear in
  $X$ over smooth functions and satisfies the Leibniz rule in $Y$. Adding and
  subtracting the same Koszul expressions gives metric compatibility and
  $nabla_X Y - nabla_Y X = [X,Y]$, respectively. Thus existence and uniqueness use only
  nondegeneracy. This is exactly the Koszul argument of @dg-thm-levi-civita
  in @dg-ch04 for a Riemannian metric; positivity is needed there for length
  and distance, not for the connection.
]

The coordinate formula is unchanged from @dg-ch04. For a $C^r$ metric with
$r >= 1$, its Christoffel coefficients are $C^(r-1)$; statements involving
curvature require the additional derivatives specified in @dg-ch05. Unless
regularity is explicitly lowered below, all fields and structures here are
smooth.

#example("Minkowski coordinates")[
  On $RR^4$ with coordinates $(t,x,y,z)$, the matrix of
  $g = -dif t^2 + dif x^2 + dif y^2 + dif z^2$ is constant. Hence every Christoffel symbol vanishes,
  and the geodesic equation reduces to $(dif^2 x^mu)/(dif s^2) = 0$. Its solutions are
  affine lines $x^mu (s) = a^mu + s b^mu$. Their tangent norm is the constant
  $-(b^0)^2 + (b^1)^2 + (b^2)^2 + (b^3)^2$, so one line can be timelike, null, or spacelike
  according to its direction. For a displacement $Delta X = (Delta t, Delta x, Delta y, Delta z)$, the invariant interval is
  $
    g(Delta X, Delta X) = -(Delta t)^2 + (Delta x)^2 + (Delta y)^2 + (Delta z)^2.
  $
  It is not a positive distance.
] <dg-extD-ex-minkowski>

== Causal cones, curves, and global causality <dg-extD-sec-causality>

#definition("Causal vectors and time orientation")[
A nonzero vector $v in T_p M$ is timelike if $g(v,v) < 0$, null if $g(v,v) = 0$,
and spacelike if $g(v,v) > 0$. A causal vector means timelike or null; we
adjoin zero when referring to the closed causal cone. Each Lorentzian tangent
space has two connected components of timelike vectors. A time orientation
is a continuous (equivalently, for a smooth Lorentzian metric, smooth)
choice of one component at every point; its vectors are future-directed, and
the opposite component is past-directed. The future causal cone is the
closure of the chosen future timelike cone.
] <dg-extD-def-causal-vector>

For the chosen signature, in a time-oriented orthonormal frame a vector
has components
  $
    v = v^0 e_0 + sum_i v^i e_i.
  $
  It is future causal precisely when
  $
    v^0 >= sqrt(sum_i (v^i)^2).
  $
  It is future timelike precisely when the inequality is
strict. In particular, the future cone is pointed and contains no nonzero
vector together with its negative. A time orientation is extra global data:
pointwise Lorentzian metrics exist whether or not their cones can be selected
consistently around all loops.

#proposition("Convexity of the future cone")[
  In a Lorentz vector space with signature $(-,+,...,+)$, the closed future cone
  is convex. A sum of future causal vectors is therefore future causal or zero.
] <dg-extD-prop-cone-convex>

#proof[
  In an orthonormal frame write a future causal vector as $(a,u)$, where
  $a >= |u|$ and $|dot|$ is the Euclidean norm on the spatial coordinates. If
  $(a,u)$ and $(b,w)$ are future causal, then
  $a+b >= |u| + |w| >= |u+w|$ by the Euclidean triangle inequality. Thus their sum
  satisfies the defining inequality. Repeated addition proves the assertion
  for any finite sum. The same inequality is preserved under limits, so the
  cone is closed.
]

#definition("Causal curve and causal relation")[
On a time-oriented Lorentzian manifold, a future-directed causal curve is a
locally Lipschitz curve $gamma: I -> M$ whose tangent is future causal or zero
almost everywhere. A timelike curve is locally Lipschitz and has timelike
tangent in one consistent time direction (future or past) almost everywhere.
For points $p, q$, write $p <= q$ if $p = q$ or a future-directed causal curve
joins $p$ to $q$; write $p << q$ if a future-directed timelike curve joins them.
Then $J^+(p)$ and $I^+(p)$ denote the corresponding causal and chronological futures.
] <dg-extD-def-causal-curve>

#proposition("Causal character along geodesics")[
  An affinely parametrized geodesic of a pseudo-Riemannian metric has constant
  tangent norm. In particular, a nonzero timelike, null, or spacelike initial
  velocity retains its causal type along the geodesic.
] <dg-extD-prop-geodesic-causal>

#proof[
  Metric compatibility and the geodesic equation give
  $
    dif / (dif s) g(dot(gamma), dot(gamma)) &= 2 g(nabla_(dot(gamma)) dot(gamma), dot(gamma)) \
             &= 0.
  $
  The norm is therefore constant, extending the constant-speed property of
  Riemannian geodesics in @dg-ch04-sec-geodesics (@dg-def-geodesic) to
  indefinite metrics. If the tangent norm is zero initially, uniqueness for
  the geodesic equation ensures a geodesic with zero initial velocity is the
  constant curve, whereas a nonconstant null geodesic satisfies
  $g(dot(gamma), dot(gamma)) = 0$ everywhere on its domain.
]

For a timelike curve parametrized by $s$, the elapsed proper time is
$
  tau = integral sqrt(-g(dot(gamma), dot(gamma))) dif s.
$
This quantity is unchanged by orientation-preserving
reparametrization. By contrast, a null curve has zero proper time, and a
spacelike curve does not represent a possible observer worldline in this
causal model.

#example("The light cone and the speed bound")[
In Minkowski coordinates, a future-directed tangent
$v = (v^0, v^1, v^2, v^3)$ is causal exactly when
$v^0 >= sqrt((v^1)^2 + (v^2)^2 + (v^3)^2)$. Along a future causal curve with $t$ as parameter,
this becomes $|dif X / dif t| <= 1$ wherever its derivative exists. Equality holds for
a null direction. Thus the light cone is the boundary of the set of
directions whose coordinate speed is at most $c=1$; the inequality is a
coordinate calculation of an invariant cone condition, not a new global
assumption.
] <dg-extD-ex-light-cone>

#example("Minkowski causal relation")[
For events $p = (t_p, X_p)$ and $q = (t_q, X_q)$ in all of Minkowski space,
$p <= q$ exactly when $t_q - t_p >= |X_q - X_p|$. For a future causal curve
$gamma(s) = (t(s), X(s))$ with endpoints at $s = a, b$, the cone inequality is
$|dot(X)| <= dot(t)$ almost everywhere. Local Lipschitz regularity lets us integrate:
  $
    |X_q - X_p| &<= integral_a^b |dot(X)| dif s \
      &<= integral_a^b dot(t) dif s = t_q - t_p.
  $
  Conversely, if the inequality holds, the
straight segment from $p$ to $q$ has constant future causal tangent (or is
constant when $p = q$). Therefore the causal relation is precisely the
coordinate future cone in this flat example.
] <dg-extD-ex-minkowski-causality>

The last equivalence is special to the full flat model and the straight-segment
argument. In a curved spacetime, local tangent cones do not alone determine
whether distant events can be joined by causal curves. Common global
hypotheses are: *chronological* (no closed future-directed timelike curves),
*causal* (no closed nonconstant causal curves), *strongly causal* (every point
has arbitrarily small neighborhoods that no causal curve can leave and later
re-enter), and *globally hyperbolic* (strongly causal and every causal diamond
$J^+(p) inter J^-(q)$ is compact).
The implication from global hyperbolicity to useful Cauchy hypersurfaces is a
substantial theorem, not a consequence of Lorentzian signature. None of these
global conditions is assumed merely by calling a metric Lorentzian.

#reference-note[
  For Lorentzian linear algebra, causal curves, and the hierarchy of causal
  conditions, see Barrett O'Neill, *Semi-Riemannian Geometry with Applications
  to Relativity*, Ch. 14, "Causality in Lorentz Manifolds," pp. 401--439. For the
  smooth Cauchy-splitting theorem for globally hyperbolic spacetimes, see
  A. N. Bernal and M. S#("\u{00E1}")nchez, "Smoothness of time functions and the metric
  splitting of globally hyperbolic spacetimes," *Communications in
  Mathematical Physics* 257 (2005), 43--50; DOI: `10.1007/s00220-005-1346-1`.
  These global results require their own hypotheses and are cited rather than
  proved here.
]

== Lorentz and Poincar#("\u{00E9}") groups <dg-extD-sec-groups>

Let $eta = op("diag")(-1, +1, +1, +1)$. The Lorentz group is
$
  op("O")(1,3) = {Lambda in op("GL")(4, RR) : Lambda^T eta Lambda = eta}.
$
Its elements preserve the Minkowski inner product. The proper orthochronous subgroup $op("SO")^+(1,3)$ is the identity
component: its elements have determinant $+1$ and preserve the chosen future
cone. The Poincar#("\u{00E9}") group is the semidirect product $RR^4 times.r op("O")(1,3)$, acting by
affine isometries $x |-> Lambda x + a$; its proper orthochronous subgroup is
$RR^4 times.r op("SO")^+(1,3)$.

#example("A Lorentz boost")[
In the $(t,x)$ plane, for rapidity $chi in RR$ define

  $ Lambda(chi) = mat(cosh chi, -sinh chi; -sinh chi, cosh chi), $
acting trivially on $y, z$.
Since $cosh^2 chi - sinh^2 chi = 1$, direct multiplication gives
$
  Lambda(chi)^T op("diag")(-1, 1) Lambda(chi) = op("diag")(-1, 1),
$
and its determinant is $1$. If
$t > |x|$, then $t' = cosh(chi) t - sinh(chi) x > 0$, since
$cosh(chi) > |sinh(chi)|$; thus the boost preserves the future cone. Setting
$v = tanh chi$ recovers the familiar velocity parameter, with $|v| < 1$.
] <dg-extD-ex-boost>

On a curved Lorentzian manifold, the orthonormal frame bundle is a principal
$op("O")(1,3)$-bundle. Choosing orientation and time orientation reduces its
structure group to $op("SO")^+(1,3)$. This *local Lorentz symmetry* describes changes
of orthonormal frame in each tangent space; it does not assert that these
changes extend to global isometries of the manifold. The Poincar#("\u{00E9}") group is the
isometry group of the standard affine Minkowski model, not a symmetry group
that every spacetime is required to possess. This is parallel to the local
trivializations and structure-group actions of principal bundles in Extended
Note C, without introducing a physical gauge field.

== Clifford algebras and spin representations <dg-extD-sec-clifford>

#definition("Clifford algebra")[
For a real vector space $V$ with nondegenerate symmetric form $g$, the real
Clifford algebra $op("Cl")(V,g)$ is the unital associative algebra generated by
$V$ subject to
$v dot w + w dot v = -2 g(v,w) 1$. In particular, $v dot v = -g(v,v) 1$. We use this sign
throughout. For an orthonormal Lorentz frame of signature $(-,+,+,+)$,
$e_0^2 = +1$ and $e_i^2 = -1$ for spatial $i = 1, 2, 3$.
] <dg-extD-def-clifford>

The quadratic relation identifies the vector space with a subspace of its
Clifford algebra and makes products of orthogonal vectors anticommute. Its
filtered dimension is $2^n$ in dimension $n$; in four dimensions its
complexification is isomorphic to $op("Mat")_4(CC)$. Consequently it has a unique
irreducible complex module $Delta tilde.eq CC^4$ up to isomorphism. In our convention the
Clifford matrices $gamma_a = c(e_a)$ obey
$ gamma_a gamma_b + gamma_b gamma_a = -2 eta_(a b) I, $
with $gamma_0^2 = +I$ and $gamma_i^2 = -I$.

#theorem("Spin cover and four-dimensional spin representation")[
The spin group consists of even products of vectors $u$ with
$g(u,u) = plus.minus 1$ in $op("Cl")(RR^(1,3), eta)$. Denote its time-orientation-preserving
component by $op("Spin")^+(1,3)$. Conjugation $v |-> a v a^(-1)$ on vectors maps this group
onto $op("SO")^+(1,3)$ as a two-to-one covering with kernel ${+1, -1}$; it is
isomorphic, as a real Lie group, to $op("SL")(2, CC)$. The complex Dirac module has
dimension four and, under the even Clifford algebra, splits into two
inequivalent two-dimensional Weyl representations.
] <dg-extD-thm-spin-rep>

#reference-note[
  Representation-theoretic statements are cited, not proved. See H. Blaine
  Lawson, Jr. and Marie-Louise Michelsohn, *Spin Geometry*, Princeton
  Mathematical Series 38, Princeton University Press, 1989, Ch. I,
  "Clifford Algebras, Spin Groups and Their Representations," pp. 7--76.
  Their Clifford convention may differ in sign; translate using the relation
  stated at the start of this chapter. The complexification and irreducible module
  statements are standard consequences of the classification of complex
  Clifford algebras.
]

The spin cover explains why spinors do not transform as ordinary vectors:
a proper orthochronous Lorentz transformation has two lifts, differing by
multiplication by $-1$, and these lifts act oppositely on a spinor. The sign
difference disappears when acting on vectors by the covering map. In four dimensions, the two Weyl
summands are the chiral spin representations; their combination is the
four-component Dirac representation used below.

== Stiefel--Whitney classes and the spin obstruction <dg-extD-sec-stiefel-whitney>

The transition functions of a real vector bundle determine characteristic
classes in cohomology with coefficients $ZZ/2$. These are topological
invariants, not differential forms built from a choice of connection.

#definition("Stiefel\u{2013}Whitney classes")[
  For a real rank-$r$ vector bundle $E->M$, its Stiefel--Whitney classes are
  classes $w_i (E) in H^i (M; ZZ/2)$, assembled into the total class
  $w(E) = 1 + w_1(E) + dots + w_r (E)$. They satisfy the following axioms:
  #set enum(numbering: "(a)")
  + Naturality: for every continuous map $f:N->M$,
    $w_i (f^* E) = f^* w_i (E)$.
  + Whitney sum: if $E,F$ are bundles over the same base, then
    $w(E plus.o F) = w(E) w(F)$, with multiplication given by the cup product.
  + Normalization: for the tautological real line bundle
    $gamma^1 -> RR P^oo$, $w_1(gamma^1)$ is the nonzero element of
    $H^1(RR P^oo; ZZ/2) tilde.eq ZZ/2$.
  + Rank: $w_i (E)=0$ for $i>r$.
]
<dg-extD-def-stiefel-whitney>

These are singular-cohomology classes with mod-two coefficients. On a smooth
manifold, a good open cover computes this cohomology by its #("\u{010C}")ech cochains; the
transition-sign and lifted-transition cocycles below are concrete instances
of that description. The vector-bundle section of @dg-ch03 (@dg-ch03-sec-bundles) provides the local
frames, while de Rham's comparison theorem in @dg-ch07 (@dg-thm-de-rham) identifies de Rham
cohomology with singular cohomology over $RR$, not with cohomology over $ZZ/2$.
The Stiefel--Whitney classes are therefore not, in general, represented by
differential forms; their mod-two obstructions are recorded by cochains rather
than by curvature forms.

#proposition("The first class obstructs orientation")[
  A real vector bundle $E->M$ is orientable if and only if $w_1(E)=0$.
] <dg-extD-prop-orientation-obstruction>

#proof[
  Choose local frames with transition functions $g_(i j)$ in
  $op("GL")(r,RR)$. The signs of $det(g_(i j))$, regarded as elements of
  $ZZ/2$, form a #("\u{010C}")ech $1$-cocycle; its class is $w_1(E)$. Reversing selected
  local frames changes this cocycle by a coboundary. It can be made zero
  precisely when the local orientations agree on every overlap, which is
  precisely a global orientation. The normalization above fixes this class
  to be nonzero for the tautological line over $RR P^oo$.
]

#theorem("Spin-lifting criterion for real vector bundles")[
  Let $E->M$ be an oriented real rank-$n$ bundle, $n >= 2$, over a smooth
  paracompact manifold, with a fiber metric and oriented orthonormal frame
  bundle $P_(op("SO")(n))$. A spin structure is a principal
  $op("Spin")(n)$-bundle $P_(op("Spin"))$ and a two-to-one equivariant bundle map
  $P_(op("Spin"))->P_(op("SO")(n))$ intertwining the actions through the
  standard cover $op("Spin")(n)->op("SO")(n)$. Such a lift exists if and only if
  $w_2(E)=0$ in $H^2(M; ZZ/2)$. For an unoriented bundle, an ordinary spin
  structure exists precisely when $w_1(E)=0$ and $w_2(E)=0$; an orientation
  must first be chosen, since $op("Spin")(n)$ covers $op("SO")(n)$, not
  $op("O")(n)$.
] <dg-extD-thm-spin-lift>

#proof-sketch[
  Take a good cover $\{U_i\}$ and oriented transition functions
  $g_(i j):U_i inter U_j->op("SO")(n)$. For each $i < j$, choose a lift
  $tilde(g)_(i j):U_i inter U_j->op("Spin")(n)$, and set
  $tilde(g)_(j i) = tilde(g)_(i j)^(-1)$ and $tilde(g)_(i i) = 1$. On a triple overlap,
  $c_(i j k)=tilde(g)_(i j) tilde(g)_(j k) tilde(g)_(k i)$ lies in the central
  kernel $\{+1,-1\}$; writing $c_(i j k)=(-1)^(a_(i j k))$ gives a
  $ZZ/2$-valued #("\u{010C}")ech $2$-cocycle. Changing the chosen lifts changes $a$ by a
  coboundary, so its class is well-defined. If this class vanishes, signs can
  be adjusted so the lifted transition functions satisfy the cocycle
  condition and glue a spin bundle. Conversely, a spin lift supplies such
  cocycle-satisfying lifts. This is the covering-group obstruction.

  In classifying-space language, the central extension gives a fibration
  $B(ZZ/2)->B(op("Spin")(n))->B(op("SO")(n))$. The fiber
  $B(ZZ/2)=K(ZZ/2,1)$ makes the obstruction to lifting the classifying map
  $M->B(op("SO")(n))$ a class in $H^2(M; ZZ/2)$, with no higher lifting
  obstructions. Its universal class is $w_2$, so its pullback is $w_2(E)$.
  The identification of this universal obstruction with the axiomatic
  Stiefel--Whitney class, and hence the global if-and-only-if theorem, is
  cited rather than fully proved here.
]

#reference-note[
  For the axioms and construction of Stiefel--Whitney classes, see A. Hatcher,
  *Vector Bundles and K-Theory*, Ch. 3, #("\u{00A7}")3.1, "Stiefel-Whitney and Chern
  Classes"; #("\u{00A7}")3.3, "Characteristic Classes as Obstructions," interprets these
  classes as obstructions to independent sections. Hatcher's #("\u{00A7}")3.3 is not a
  spin-lifting theorem. His Proposition 3.8 in #("\u{00A7}")3.1 identifies $w_2(E_"RR")$
  with the mod-two reduction of $c_1(E)$ for a complex bundle; its following
  example applies this to the Hopf line over $S^2$. The example here instead
  exhibits the obstruction directly through its clutching loop. The lifting
  criterion used here is cited, not proved
  in full: see H. Blaine Lawson, Jr. and Marie-Louise Michelsohn, *Spin
  Geometry*, Ch. II, #("\u{00A7}")1, "Spin structures on vector bundles," pp. 78--84, for
  an oriented Euclidean bundle and its $op("SO")(n)$-frame bundle. The #("\u{010C}")ech
  signs and the classifying-space formulation above explain the obstruction
  mechanism; the universal identification with $w_2$ is part of the cited
  characteristic-class and lifting theory.
  The online book is available at
  #link("https://pi.math.cornell.edu/~hatcher/VBKT/VBpage.html")[Hatcher's page].
]

#example("An oriented plane bundle without a spin structure")[
  Let $E->S^2$ be the oriented real $2$-plane bundle obtained by gluing two
  trivial bundles over disks along their common equator with clutching map
  $g(e^(i theta))=R_theta$ in $op("SO")(2)$, a rotation of winding number one
  (the underlying real bundle of the Hopf line). The cover
  $op("Spin")(2)->op("SO")(2)$ is the degree-two circle cover. A lift of this
  clutching loop would return to the opposite point of the spin circle after
  one circuit, so it is not a closed loop and no spin lift exists. The
  criterion above gives $w_2(E) != 0$; since $H^2(S^2; ZZ/2) tilde.eq ZZ/2$,
  this class is its generator, evaluating to $1$ on the mod-two fundamental
  class. The bundle is oriented, so the failure is specifically the
  $w_2$-obstruction, not $w_1$.
] <dg-extD-ex-nonspin-plane-bundle>

The spin cover in @dg-extD-thm-spin-rep is exactly the double cover needed for
the spinor bundle below: its kernel $-1$ acts trivially on vectors but
nontrivially on the Dirac module, so the spin representation cannot be applied
to the ordinary frame bundle unless that bundle has been lifted. With a lift,
the associated spinor bundle and its induced connection support the Dirac
operator developed below. Thus $w_2$ is the topological obstruction;
connection and Dirac constructions are subsequent geometric data. For the
spacetime frame bundle, orientation and time orientation are both needed to
reduce to $op("SO")^+(1,3)$; the tangent-bundle version is stated in
@dg-extD-thm-spin-obstruction.

== Spin structures and spinor bundles <dg-extD-sec-spin-bundles>

Assume from now on that $(M,g)$ is oriented and time-oriented. Let
$F_(op("SO")^+)(M)$ denote its principal bundle of oriented, time-oriented orthonormal
frames with group $op("SO")^+(1,3)$.

#definition("Spin structure")[
A spin structure on $(M,g)$ is a principal $op("Spin")^+(1,3)$-bundle
$P_op("Spin") -> M$ together with a two-to-one bundle map
$lambda : P_op("Spin") -> F_(op("SO")^+)(M)$ that intertwines the right group actions through the
covering homomorphism $op("Spin")^+(1,3) -> op("SO")^+(1,3)$. The map restricts on each fiber
to the double cover of the corresponding frame group.
] <dg-extD-def-spin-structure>

#theorem("Existence and classification of spin structures")[
An oriented, time-oriented Lorentzian four-manifold admits a spin structure
if and only if its second Stiefel--Whitney class $w_2(T M) in H^2(M; ZZ/2)$ vanishes.
If it admits one, the isomorphism classes of spin structures form a torsor
for $H^1(M; ZZ/2)$; in particular, existence need not mean uniqueness.
] <dg-extD-thm-spin-obstruction>

#reference-note[
  Cited global lifting theorem. See Lawson--Michelsohn, *Spin Geometry*, Ch. II,
  #("\u{00A7}")1, "Spin structures on vector bundles," pp. 78--84, for the obstruction and
  choices of spin lift; see also the associated spinor bundles and connections
  in Ch. II, #("\u{00A7}")#("\u{00A7}")3--4, pp. 93--111. The criterion is applied here to the
  oriented rank-four tangent bundle after choosing both orientation and time
  orientation. If either reduction is unavailable, Pin structures and a
  different obstruction problem are needed; they are outside these notes.
]

Given a spin structure and the complex Dirac module $Delta$, the associated
spinor bundle is $S = P_op("Spin") times_rho Delta -> M$, where $rho$ is the spin representation.
It has complex rank four. Clifford multiplication is a bundle map
$c : T M times.o CC -> op("End")(S)$ satisfying the pointwise Clifford relation. The construction
is a special case of the associated-bundle construction in @dg-ch03 and
Extended Note C; the global spin structure is the additional topological
input that ordinary tensor bundles do not require.

#example("The standard spin structure on Minkowski space")[
Minkowski space $RR^4$ is contractible, so $H^2(RR^4; ZZ/2) = 0$ and
$H^1(RR^4; ZZ/2) = 0$. Its oriented, time-oriented orthonormal frame bundle
therefore has a spin lift, unique up to isomorphism. In the global constant
frame, the resulting spinor bundle is the product $RR^4 times CC^4$; a spinor field is
a smooth function $psi : RR^4 -> CC^4$. This triviality is a property of the example,
not a general property of spinor bundles on curved manifolds.
] <dg-extD-ex-minkowski-spin>

#example("Two spin structures on a spatially periodic flat spacetime")[
Consider the spatially compactified flat spacetime $M = RR_t times S^1 times RR^2$
with Lorentzian metric $g = -dif t^2 + dif theta^2 + dif y^2 + dif z^2$
($theta in RR slash 2 pi ZZ$). Its tangent bundle is globally trivialized by the
oriented, time-oriented orthonormal frame $(partial_t, partial_theta, partial_y, partial_z)$,
so $w_2(T M) = 0$ and spin structures exist. Because $M$ deformation retracts onto
$S^1$, however, $H^1(M; ZZ/2) tilde.equiv ZZ/2$; by @dg-extD-thm-spin-obstruction,
there are *two* non-isomorphic spin structures. Quotienting the trivial spin
bundle $RR^4 times op("Spin")^+(1,3)$ over the universal cover $RR^4$ by the deck
translation $(t, theta, y, z) |-> (t, theta + 2 pi, y, z)$ lifted either by $+I$
or by $-I in ker(op("Spin")^+(1,3) -> op("SO")^+(1,3))$ produces, respectively,
*periodic* spinor fields $psi(t, theta + 2 pi, y, z) = psi(t, theta, y, z)$ and
*antiperiodic* spinor fields $psi(t, theta + 2 pi, y, z) = -psi(t, theta, y, z)$.
Both share the same local flat Dirac formula on every contractible chart, yet arise
from inequivalent spin lifts: as plain complex vector bundles they are isomorphic
(multiplying by $e^(i theta / 2)$ on the universal cover identifies periodic and
antiperiodic sections), but they are inequivalent as spinor bundles equipped with
their induced flat spin connections, whose holonomy around $S^1$ is $+I$ versus $-I$.
] <dg-extD-ex-periodic-spin>

== Spin connection and Dirac operator <dg-extD-sec-dirac>

The Levi-Civita connection preserves the Lorentzian metric, so it induces a
connection on the orthonormal frame bundle and, after lifting to a spin
structure, a connection $nabla^S$ on the spinor bundle. This is the spinorial
version of the connection on an associated vector bundle from @dg-ch03.
Its defining compatibility with Clifford multiplication is
$ nabla^S_X (c(Y) psi) = c(nabla_X Y) psi + c(Y) nabla^S_X psi $
for vector fields $X, Y$ and spinor fields $psi$.

To make the sign in a local formula explicit, choose a local oriented,
time-oriented orthonormal frame $e_a$ with $g(e_a, e_b) = eta_(a b)$, and define
$ nabla_X e_b = omega^a_b (X) e_a, quad omega_(a b) = eta_(a c) omega^c_b = g(e_a, nabla_X e_b); $
metric compatibility gives $omega_(a b) = -omega_(b a)$. Write $gamma_a = c(e_a)$ and
$gamma^a = eta^(a b) gamma_b$. In this convention the spin connection is
$ nabla^S_X psi = X(psi) - 1/4 omega_(a b)(X) gamma^a gamma^b psi, $
with repeated frame indices summed.
Indeed, the Clifford relation gives
$
  [gamma^a gamma^b, gamma_c] = 2(delta^a_c gamma^b - delta^b_c gamma^a).
$
Antisymmetry of $omega_(a b)$ then implies
$
  [-1/4 omega_(a b) gamma^a gamma^b, gamma_c] = omega^a_c gamma_a,
$
exactly the correction needed for the
compatibility identity. The minus sign is tied to the Clifford relation
$v dot v = -g(v,v)$ fixed above.

#definition("Lorentzian Dirac operator")[
In a local orthonormal frame with $epsilon_a = g(e_a, e_a) in {-1, +1}$, the Dirac
operator on smooth spinor fields is
$ D psi = sum_a epsilon_a c(e_a) nabla^S_(e_a) psi. $
This is the invariant contraction of the
spinor covariant derivative with Clifford multiplication and the inverse
metric; the expression is independent of the chosen orthonormal spin frame.
] <dg-extD-def-dirac>

Under a right change of local spin frame $s' = s dot A$, the component column of
a fixed spinor changes from $psi$ to $rho(A^(-1)) psi$, while the orthonormal
frame changes by the covering image of $A$ in $op("SO")^+(1,3)$. Clifford
compatibility ensures that $D$ is independent of the frame. In Riemannian
signature the principal symbol of $D$ is invertible on every nonzero covector,
so $D$ is elliptic; in Lorentzian signature the
Clifford relation makes the principal symbol singular along the null cone and
gives $D^2$ the principal part of a wave operator, making the Lorentzian Dirac
equation hyperbolic rather than elliptic.

#example("The flat Dirac operator and the wave operator")[
In the constant Minkowski spin frame, $nabla^S_(partial_mu) = partial_mu$ and the preceding
definition gives
$ D = -gamma_0 partial_t + gamma_1 partial_x + gamma_2 partial_y + gamma_3 partial_z. $
The anticommutation relations cancel all mixed
second derivatives in $D^2$; using $gamma_0^2 = +I$ and $gamma_i^2 = -I$ gives
$ D^2 = (partial_t^2 - partial_x^2 - partial_y^2 - partial_z^2) I. $
If the wave operator is
$
  square_g = -partial_t^2 + partial_x^2 + partial_y^2 + partial_z^2.
$
Then $D^2 = -square_g I$. This direct calculation
exhibits the first-order square root of the scalar wave operator and checks
the Clifford sign convention in coordinates. On the periodic spacetime
$RR_t times S^1 times RR^2$ of @dg-extD-ex-periodic-spin, this exact local
expression (with $partial_theta$ in place of $partial_x$) governs both the
periodic and antiperiodic spin structures, which differ only globally.
] <dg-extD-ex-flat-dirac>

On a curved spin manifold, the corresponding square relates the connection
wave operator to curvature; this is the Lorentzian counterpart of the
Bochner--Lichnerowicz identity in Riemannian spin geometry. Its exact written
sign depends on the definitions of Clifford multiplication and the rough
Laplacian, so no sign-sensitive formula is asserted here.

#reference-note[
  For spinor-bundle connections and the Dirac construction, see Lawson--Michelsohn,
  *Spin Geometry*, Ch. II, #("\u{00A7}")#("\u{00A7}")3--5, especially #("\u{00A7}")5, "The Dirac operators,"
  pp. 93--134; their account develops the connection and curvature identities
  and the Riemannian Lichnerowicz formula. The Lorentzian operator here uses the
  explicitly stated signature and Clifford convention; the flat-coordinate
  computation above fixes the wave-operator sign without importing a different
  convention. The representation-theoretic construction and global spin-lift
  criterion are not reproved in this chapter.
]

#pagebreak()

== Exercises <dg-extD-sec-exercises>

#exercise("Classify directions in a local frame")[
In a four-dimensional orthonormal frame with signature $(-,+,+,+)$, classify
the vectors $(2,1,1,1)$, $(1,1,0,0)$, and $(1,2,0,0)$ as timelike, null, or
spacelike. For each causal vector, decide whether it is future- or
past-directed in the convention $e_0$ future-directed.
] <dg-extD-ex-local-causal-types>

#exercise("Causal curves and separated events")[
Use the future-cone inequality to show that no future causal curve in
Minkowski space joins $(0,0,0,0)$ to $(1,2,0,0)$. Then determine whether a
causal curve can join $(0,0,0,0)$ to $(2,1,1,0)$, and justify the answer.
] <dg-extD-ex-causal-separated>

#exercise("Check a boost")[
For the boost matrix in the worked example, compute its action on the null
vectors $(1,1)$ and $(1,-1)$. Show that each remains null and determine its
transformed slope. Explain why the future cone is preserved for every real
rapidity $chi$.
] <dg-extD-ex-boost-exercise>

#exercise("Clifford signs and the flat Dirac square")[
Starting only from $gamma_0^2 = +I$, $gamma_i^2 = -I$, and
$gamma_a gamma_b = -gamma_b gamma_a$ for $a != b$, expand the square of the flat Dirac operator
and verify that all mixed derivative terms vanish. Compare the resulting
operator with $square_g$ under the convention of this chapter.
] <dg-extD-ex-dirac-square>

#exercise("Topological obstruction to spinors")[
State the spin-existence criterion for an oriented, time-oriented Lorentzian
four-manifold in terms of $w_2(T M)$. Explain what additional information is
needed to decide whether a spin structure, if it exists, is unique.
] <dg-extD-ex-spin-obstruction>

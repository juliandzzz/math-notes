#import "/notes/common/template.typ": definition, theorem, lemma, proposition, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note, lean-source
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/09-differential-geometry/lib.typ": reading-guide
#import "/notes/common/diagrams.typ": dgm-img
#import "/notes/common/lean.typ": lean-snippet

= Smooth manifolds and tensor fields <dg-ch01>

Locally, a circle or a sphere looks like an open interval or a disk in Euclidean space, so continuity and topological invariants from Part V behave just as they do in $RR^n$. Calculus, however, needs more than topology: a homeomorphism such as $x |-> x^(1/3)$ on $RR$ bends a cusp into a line, so asking whether a function on a topological space is "differentiable" makes no sense until we restrict the allowed changes of local coordinates.

How can we equip an abstract topological space---with no ambient Euclidean space in which to form difference quotients---with enough coordinate overlap structure to make derivatives, tangent vectors, and differential equations intrinsic, while also ensuring we can patch local coordinate constructions together across the entire space?

#prerequisites[
  - *Formal topological foundations (Part V):* Topological spaces, Hausdorffness ($T_2$), second countability, subspaces, compactness, and paracompactness with locally finite refinements from Part V, #part-ref(<co3-unit-topology>, [Chapter 1, Metric and Topological Spaces]) and #part-ref(<co3-sec-paracompact>, [paracompactness and partitions of unity]).
  - *Formal multivariable calculus and linear algebra (Parts IV & VI):* Vector spaces, dual spaces, tensor products, and determinants from Part IV (#part-ref(<co3-unit-modules>, [Modules and Vector Spaces]), #part-ref(<co3-unit-operators>, [Linear Operators and Structure])); Fr#("\u{00E9}")chet derivatives, Jacobians, the multivariable chain rule, symmetry of mixed partial derivatives, and the inverse function theorem from Part VI, #part-ref(<ra-u03-sec-multivariable>, [Chapter 3 (multivariable differentiation)]).
  - *Informal intuition (for motivation only):* Parametric curves and surfaces in $RR^3$ motivate tangent planes and normal levels, and are never used inside Core proofs.
]

#reading-guide((
  (
    [Smooth atlases, maps, and chart-independence],
    [Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chs. 1--2, pp. 1--49; MIT OCW 18.965, L1--2],
    [@dg-ch01-sec-charts],
  ),
  (
    [Constant-rank theorem, regular values, and boundary manifolds],
    [Lee, *Introduction to Smooth Manifolds*, Ch. 4, pp. 77--97; Ch. 1, pp. 25--30],
    [@dg-thm-constant-rank],
  ),
  (
    [Bump functions and smooth partitions of unity],
    [Lee, *Introduction to Smooth Manifolds*, Ch. 2, pp. 40--48],
    [@dg-ch01-sec-partitions],
  ),
  (
    [Tangent/cotangent bundles, vector fields, Lie bracket, and tensors],
    [Lee, *Introduction to Smooth Manifolds*, Ch. 3, pp. 50--76; Ch. 8, pp. 174--190; Ch. 12; MIT OCW 18.965, L3, L6--7],
    [@dg-ch01-sec-tangent],
  ),
))

== Charts and smooth maps <dg-ch01-sec-charts>

To import calculus onto a topological space $M$, we cover $M$ by homeomorphisms onto open sets of $RR^n$ and require that on every overlap, the map translating one coordinate system into another is infinitely differentiable ($C^oo$).

#recall("Multivariable derivatives and the chain rule")[
  By #part-ref(<ra-u03-sec-multivariable>, [Part VI, Chapter 3]) and #part-ref(<ra-u03-def-frechet>, [the Fr#("\u{00E9}")chet derivative]), a map $F : V -> RR^m$ on an open subset $V subset.eq RR^n$ is $C^r$ ($r >= 1$) when all partial derivatives of order up to $r$ exist and are continuous, and $C^oo$ (*smooth*) when it is $C^r$ for every $r >= 1$. Composition preserves $C^r$ and $C^oo$ regularity by the multivariable chain rule: $D(G compose F)(x) = D G(F(x)) compose D F(x)$.
]

#definition("Smooth atlas and manifold")[
  A *chart* on a topological space $M$ is a pair $(U, phi)$ where $U subset.eq M$ is open
  and $phi : U -> V$ is a homeomorphism onto an open set $V subset.eq RR^n$. Two charts
  $(U, phi)$ and $(W, psi)$ are *smoothly compatible* when either $U inter W = emptyset$ or both transition maps
  $psi compose phi^(-1) : phi(U inter W) -> psi(U inter W)$ and its inverse are $C^oo$:
  $
    (U, phi), (W, psi) "compatible" &<=> U inter W = emptyset "or" \
      &quad (psi compose phi^(-1) "and" phi compose psi^(-1) "are" C^oo).
  $
  A *smooth atlas* $cal(A)$ is a family of pairwise smoothly compatible charts covering $M$ ($union.big_((U, phi) in cal(A)) U = M$). A *smooth
  $n$-manifold* is a Hausdorff, second-countable topological space equipped with a maximal
  smooth $n$-atlas $cal(A)_M$. A map $f : M -> N$ is *smooth* when every local
  coordinate representative is smooth:
  $
    f "is smooth" &<=> forall (U, phi) in cal(A)_M, forall (W, psi) in cal(A)_N, \
      &quad psi compose f compose phi^(-1) "is" C^oo "on" phi(U inter f^(-1)(W)).
  $
] <dg-def-atlas>

#dgm-img("differential-geometry-chapters-ch01-smooth-structures-29")

Every clause in @dg-def-atlas does real work. Requiring $M$ to be Hausdorff rules out pathological non-separated spaces such as the "line with two origins" (obtained by gluing two copies of $RR$ along $RR without {0}$), where limits of sequences are not unique. Second countability rules out uncountably long lines and will guarantee paracompactness in @dg-ch01-sec-partitions. Maximality of the atlas removes dependence on any single covering family: Zorn's lemma (or simply taking the collection of *all* charts smoothly compatible with a given atlas) enlarges any smooth atlas uniquely to a maximal one.

For $C^r$ manifolds, replace $C^oo$ transitions by $C^r$ transitions with $r >= 1$; a $C^r$ map is defined in the same chartwise way. Note that compatibility cannot be bypassed: on $RR$, the identity chart $(RR, x |-> x)$ and the homeomorphism $(RR, x |-> x^3)$ are each valid single-chart smooth atlases, yet their transition map $u |-> u^(1/3)$ fails to be differentiable at $0$, so they define *distinct* maximal smooth structures on the same topological line.

#lemma("Chart-independence of smoothness")[
  Let $M, N$ be smooth manifolds and let $f : M -> N$. If the coordinate
  representative of $f$ is smooth in one source chart and one target chart at
  each point, then it is smooth in every pair of charts.
] <dg-lem-chart-independence>

#proof[
  On an overlap, a second representative is the composite of the first with a
  source transition map on the right and a target transition map on the left:
  $
    psi' compose f compose phi'^(-1) = (psi' compose psi^(-1)) compose (psi compose f compose phi^(-1)) compose (phi compose phi'^(-1)).
  $
  Each transition map is smooth by atlas compatibility, so the multivariable chain
  rule makes this composite smooth. The same argument applies to $C^r$ maps at
  the common regularity $r$.
]

#example("The sphere from two charts")[
  Write $S^n = {(x_0, ..., x_n) in RR^(n+1) : |x| = 1}$. Stereographic projection
  from the north pole $N = (1, 0, ..., 0)$ defines $phi_N : S^n without {N} -> RR^n$ by
  $phi_N (x_0, x') = x' / (1 - x_0)$, and projection from the south pole $S = (-1, 0, ..., 0)$ defines
  $phi_S : S^n without {S} -> RR^n$ by $phi_S (x_0, x') = x' / (1 + x_0)$.
  On the overlap $S^n without {N, S}$, direct substitution using $|x'|^2 = 1 - x_0^2$ gives
  $
    (phi_S compose phi_N^(-1))(u) = u / (|u|^2), quad u in RR^n without {0}.
  $
  This inversion is smooth away from $u = 0$ and equals its own inverse, so the two charts form a smooth atlas generating the standard smooth structure on $S^n$. For $n >= 1$, a single chart cannot cover compact $S^n$ because no nonempty open subset of $RR^n$ is compact. For $n = 0$, the two-point space $S^0$ cannot be a single chart in the one-point space $RR^0$.
] <dg-ex-sphere-charts>

Once smoothness of maps is coordinate-independent, we classify maps by the pointwise linear rank of their coordinate Jacobian $D(psi compose f compose phi^(-1))$. Even without yet constructing the intrinsic tangent space $T_p M$ (done in @dg-ch01-sec-tangent), notice that by @dg-lem-chart-independence and the chain rule, injectivity, surjectivity, and the rank of the Jacobian matrix at $p$ are independent of the charts chosen around $p$ and $f(p)$; in @dg-ch01-sec-tangent these become properties of the coordinate-free differential $dif f_p : T_p M -> T_(f(p)) N$.

#definition("Submanifolds and regular maps")[
  For a smooth map $f : M^n -> N^m$, its differential at $p$ is
  $dif f_p : T_p M -> T_(f(p)) N$ (represented in charts by the Jacobian). The map is an *immersion* if $dif f_p$ is injective at every $p in M$:
  $
    forall p in M, forall v, w in T_p M, quad (dif f_p (v) = dif f_p (w) ==> v = w).
  $
  It is a *submersion* if $dif f_p$ is surjective at every $p in M$:
  $
    forall p in M, forall u in T_(f(p)) N, exists v in T_p M, quad dif f_p (v) = u.
  $
  An *embedding* is an injective immersion that is a homeomorphism onto its image with the subspace
  topology:
  $
    f "is an embedding" &<=> f "is an injective immersion and" \
      &quad forall U subset.eq M "open", exists V subset.eq N "open", quad f(U) = V inter f(M).
  $
  An *embedded submanifold* of dimension $k$ is a subset $S subset.eq M$ admitting a slice chart around every point:
  $
    forall p in S, exists (U, phi) "chart of" M "about" p, \
    quad phi(U inter S) = phi(U) inter (RR^k times {0}).
  $
] <dg-def-regular-maps>

Immersion is a purely local rank condition on $dif f_p$, whereas *embedding* adds
the global topological requirement that $f$ is a homeomorphism onto its image in
the subspace topology. An injective immersion can fail to be an embedding: an
irrational line winding around the torus $T^2$ (@dg-exer-embedding) has injective differential everywhere,
yet its image is dense in the torus, so every neighborhood of $f(0)$ in the subspace topology meets points with arbitrarily large parameter $t$, preventing $f^(-1)$ from being continuous.

#example("Embedding, submersion, and a non-embedded immersion")[
  + *Embedding:* The inclusion $i : S^1 arrow.hook RR^2$ has injective differential everywhere and is a homeomorphism onto $S^1$ with the subspace topology; in stereographic or polar charts, $S^1$ matches a coordinate line $RR times {0}$.
  + *Submersion:* Projection $pi : S^1 times RR -> S^1$, $(p, t) |-> p$, has surjective differential everywhere and is locally the projection $(theta, t) |-> theta$.
  + *Injective immersion that is not an embedding:* For irrational $alpha$, $gamma : RR -> T^2$, $t |-> (e^(i t), e^(i alpha t))$ satisfies $dif gamma_t != 0$ and is injective, yet its dense image fails to be a coordinate slice in any chart around $gamma(0)$.
] <dg-ex-immersion-submersion>

Why do immersions locally look like inclusions of coordinate planes and submersions locally look like projections? The analytic engine behind every local normal form in differential geometry is the inverse function theorem from multivariable calculus (#part-ref(<ra-u03-thm-ift>, [Part VI, Chapter 3])).

#theorem("Euclidean inverse-function theorem")[
  Let $U subset.eq RR^n$ be open, let $F : U -> RR^n$ be $C^r$ with $r >= 1$, and let
  $p in U$. If $D F(p)$ is invertible, then there are open neighborhoods
  $U_0$ of $p$ and $V_0$ of $F(p)$ such that $F : U_0 -> V_0$ is a $C^r$
  diffeomorphism.
] <dg-thm-inverse-function>

#reference-note[
  The analytic inverse-function theorem is established in multivariable calculus (#part-ref(<ra-u03-thm-ift>, [Part VI, Chapter 3])); this course proves its geometric constant-rank consequence.
  See Lee, *Introduction to Smooth Manifolds*, Ch. 2, "Smooth Maps," pp. 32--49,
  and Ch. 4, "Submersions, Immersions, and Embeddings," pp. 77--97.
]

When $D F(p)$ has rank $k$ that stays constant on an open neighborhood of $p$, we can straighten out *both* the domain and codomain coordinates around $p$ and $f(p)$ simultaneously.

#theorem("Constant-rank theorem")[
  Let $f : M^n -> N^m$ be $C^r$, $r >= 1$, and suppose $op("rank")(dif f_q) = k$ is constant
  on a neighborhood of $p$. There are $C^r$ charts about $p$ and $f(p)$ in
  which $f$ is $(x_1, ..., x_n) |-> (x_1, ..., x_k, 0, ..., 0)$. In particular, a
  submersion is locally a projection, and an immersion is locally the standard
  inclusion of a coordinate plane.
] <dg-thm-constant-rank>

*Proof strategy.* Use an invertible $k times k$ minor of $D F(p)$ to replace the first $k$ source coordinates by the first $k$ components of $F$ via the inverse function theorem. Constant rank $k$ forces the remaining target components to be independent of $y_(k+1), ..., y_n$, allowing a second coordinate change on the target to subtract them off to zero.

#proof[
  In arbitrary charts write $f$ as $F : U subset.eq RR^n -> RR^m$. After reordering
  coordinates, some $k times k$ minor of $D F(p)$ is invertible. The map
  $G(x) = (F_1 (x), ..., F_k (x), x_(k+1), ..., x_n)$ has invertible derivative at $p$, so
  the $C^r$ inverse-function theorem makes it a local coordinate change. In
  the new source coordinates $y = G(x)$, the first $k$ components of $F compose G^(-1)$
  are $y_1, ..., y_k$. Write the remaining components as $H(y)$. Since the rank of the
  full derivative is $k$ on an open neighborhood of $G(p)$ and the top-left $k times k$ block is $I_k$, every column of $D H$ in a direction
  $y_(k+1), ..., y_n$ must vanish, for otherwise extending the $k times k$ identity block would raise the rank above $k$. On a
  smaller product ball, the mean-value theorem implies that $H$
  depends only on $y_1, ..., y_k$. Writing $z' = (z_1, ..., z_k)$, the target diffeomorphism
  $
    (z_1, ..., z_m) |-> (z', z_(k+1) - H_1 (z'), ..., z_m - H_(m-k) (z'))
  $
  subtracts this dependence. The resulting representative is exactly
  $(y_1, ..., y_k, 0, ..., 0)$. For $k = m$ this is a projection; for $k = n$ it is an
  inclusion.
]

#example("Where constant rank fails: the fold map")[
  The hypothesis that $op("rank")(dif f_q)$ is constant on an open neighborhood of $p$ cannot be relaxed to pointwise constancy at $p$ alone. The fold map $f : RR -> RR$, $f(x) = x^2$, has rank $0$ at $x = 0$ and rank $1$ for every $x != 0$. No charts around $0$ can straighten $f$ to a constant map $0$ or to the identity $y$, because $f$ is neither locally constant nor locally injective near $0$.
] <dg-ex-constant-rank-fold>

The constant-rank theorem gives an effortless way to construct manifolds implicitly as level sets $f^(-1)(y)$, without building atlases by hand.

#theorem("Regular-value theorem")[
  Let $f : M^n -> N^m$ be smooth, and let $y in N$ be a *regular value*, meaning
  $dif f_p : T_p M -> T_y N$ is surjective at every point of the fiber:
  $
    forall p in f^(-1)(y), quad op("im")(dif f_p) = T_y N.
  $
  Then $f^(-1)(y)$ is either empty or an embedded $(n-m)$-dimensional submanifold of $M$, and for every
  $p in f^(-1)(y)$,
  $
    T_p (f^(-1)(y)) = ker(dif f_p).
  $
] <dg-thm-regular-value>

#proof[
  At each $p$ in the level set, an invertible $m times m$ minor of $dif f_p$ (in charts)
  remains invertible on a neighborhood by continuity of the determinant. Hence $f$ has constant maximal rank $m$ near $p$. The constant-rank theorem then gives
  coordinates in which $f$ is projection onto the first $m$ coordinates, $(x_1, ..., x_n) |-> (x_1, ..., x_m)$, sending $p$ to $(y_1, ..., y_m)$. In this chart the
  level set is the slice $x_1 = y_1, ..., x_m = y_m$---a coordinate plane of dimension $n - m$---with tangent space $ker(dif f_p)$.
]

#example("A regular level sphere")[
  Let $f : RR^3 -> RR$ be $f(x, y, z) = x^2 + y^2 + z^2$. Its differential is $dif f_(x,y,z) = (2x, 2y, 2z)$, which is surjective everywhere except at $(0,0,0)$. For every
  $p in f^(-1)(1) = S^2$, $dif f_p (v) = 2 p dot v$ is a nonzero linear functional; hence $1$ is a regular value, making the unit sphere an embedded $2$-manifold with
  $
    T_p S^2 = {v in RR^3 : p dot v = 0}.
  $
  By contrast, $0$ is *not* a regular value: $f^(-1)(0) = {(0,0,0)}$ is a single point rather than a surface, and for $g(x,y) = x^2 - y^2$, the singular level $g^(-1)(0)$ is a pair of crossing lines rather than a submanifold.
] <dg-ex-regular-value-sphere>

Many natural geometric domains---closed disks, cylinders, and compact sublevel sets ${f <= c}$---have boundaries where points only look like half of Euclidean space rather than a full open ball. To state Stokes' theorem in Chapter 3, we allow charts taking values in a closed half-space.

#definition("Manifolds with boundary")[
  A smooth $n$-manifold with boundary is a Hausdorff, second-countable space locally modeled on relatively open
  subsets of $H^n = {x in RR^n : x_n >= 0}$, such that whenever two charts $(U, phi)$ and $(W, psi)$ overlap ($U inter W != emptyset$), the transition extends to a diffeomorphism preserving $x_n = 0$:
  $
    exists tilde(U), tilde(V) subset.eq RR^n "open", exists tilde(Phi) : tilde(U) -> tilde(V) C^oo "diffeomorphism", \
    phi(U inter W) = tilde(U) inter H^n, quad tilde(Phi)|_(phi(U inter W)) = psi compose phi^(-1), \
    "and" quad tilde(Phi)(tilde(U) inter {x_n = 0}) = tilde(V) inter {x_n = 0}.
  $
] <dg-def-manifold-boundary>

In a boundary chart, a point mapping to $x_n = 0$ is a *boundary point*, while a point mapping to $x_n > 0$ is an *interior point*. By invariance of domain (or the inverse function theorem on $x_n > 0$ and the boundary-preserving extension of transition maps), an interior point can never become a boundary point in another chart.

#proposition("The boundary inherits a smooth structure")[
  In a boundary chart $(U, phi)$, the points with $phi(p)_n = 0$ form $partial M$:
  $
    partial M &= {p in M : exists (U, phi) "about" p, phi(p)_n = 0} \
      &= {p in M : forall (U, phi) "about" p, phi(p)_n = 0}.
  $
  Boundary-preserving coordinate changes make this set independent of the chart;
  the restricted charts give $partial M$ a smooth manifold structure without boundary of dimension
  $n - 1$.
] <dg-prop-boundary-smooth>

#proof[
  Restrict each boundary-preserving transition map and its inverse to $x_n = 0$.
  These restrictions are smooth inverse maps between open subsets of
  the hyperplane $RR^(n-1) times {0}$, so the restricted charts form a smooth atlas on $partial M$.
]

#example("The closed disk")[
  The closed unit disk $D^n = {x in RR^n : |x| <= 1}$ is a smooth manifold with
  boundary: near any point $p in S^(n-1)$ where say $p_n > 0$, solving $x_n = sqrt(1 - |x'|^2)$ gives a boundary chart mapping $D^n$ near $p$ onto a half-space $y_n = sqrt(1 - |x'|^2) - x_n >= 0$. Its induced boundary manifold is the sphere $partial D^n = S^(n-1)$.
] <dg-ex-boundary-disk>

#remark("Boundary regularity")[
  At a boundary point $p in partial M$, a function $f : M -> RR$ is *smooth* near $p$ (so $f in C^oo (M)$) when in a half-space chart $(U, phi)$ the coordinate representative $f compose phi^(-1)$ extends to a smooth function $tilde(f)$ on an open neighborhood of $phi(p)$ in $RR^n$; boundary-preserving transition extensions make this independent of the chart, and for $n >= 1$ continuity from the dense interior ${x_n > 0}$ uniquely determines every partial derivative $partial_i tilde(f)(phi(p))$ on ${x_n = 0}$. The open-set inverse-function and constant-rank theorems apply when both source and target points have open Euclidean charts, including when a boundary $partial M$ is considered as a manifold in its own right. At a boundary point of the source or target, the appropriate boundary versions require additional hypotheses.
]

== Bump functions and partitions of unity <dg-ch01-sec-partitions>

Knowing how to differentiate on a single chart is only half the battle: how do we build *global* smooth objects---such as metrics, connections, or integrals---by blending local chart data without introducing kinks at chart boundaries? In complex or algebraic geometry, analytic functions cannot be zero on a nonempty open set without vanishing identically, so local pieces cannot be cut off smoothly. Real $C^oo$ functions, by contrast, admit flat cutoff functions.

#recall("Paracompactness and locally finite refinements")[
  By #part-ref(<co3-sec-paracompact>, [Part V, Chapter 1 (paracompactness and partitions of unity)]) and #part-ref(<co3-def-paracompact>, [the definition of paracompact spaces]), a topological space is *paracompact* if every open cover admits a locally finite open refinement (each point has a neighborhood meeting only finitely many sets in the refinement). Every Hausdorff, second-countable, locally compact space---and in particular every Hausdorff, second-countable topological $n$-manifold---is paracompact and admits locally finite shrinkings.
]

#definition("Support and bump functions")[
  For a smooth function $f : M -> RR$, its *support* is
  $op("supp")(f) = op("cl")_M ({p in M : f(p) != 0})$. A *bump function* supported in an open
  set $U$ is a smooth function $b : M -> [0, 1]$ with compact support contained
  in $U$; it is a *cutoff* for a compact $K subset.eq U$ if $b = 1$ on $K$:
  $
    b "is a bump in" U &<=> b in C^oo (M), quad b(M) subset.eq [0, 1], \
      &quad op("supp")(b) "is compact and" op("supp")(b) subset.eq U, \
    b "is a cutoff for" K &<=> b "is a bump in" U "and" forall p in K, b(p) = 1.
  $
] <dg-ch01-def-support-bump>

#example("An explicit Euclidean bump")[
  Define the flat function
  $
    h(t) = cases(exp(-1/t) & "if" t > 0, 0 & "if" t <= 0).
  $
  Every derivative on $t > 0$ is a polynomial in $1/t$ times $exp(-1/t)$, so
  all derivatives tend to zero as $t -> 0^+$;
  hence $h$ is $C^oo$ on $RR$ even though its Taylor series at $0$ is identically zero. For $n >= 1$,
  $
    b_n (x) = h(1 - |x|^2) = cases(exp(-1 / (1 - |x|^2)) & "if" |x| < 1, 0 & "if" |x| >= 1)
  $
  is smooth, strictly positive on the open unit ball, and has support the closed unit
  ball. The vanishing of every derivative at the boundary is what makes the
  extension by zero smooth.
] <dg-ch01-ex-bump-rn>

By normalizing $h(t) / (h(t) + h(1 - t))$, we immediately transport this Euclidean cutoff into any coordinate chart.

#proposition("A bump in a coordinate ball")[
  Let $(U, phi)$ be a chart on a smooth manifold with or without boundary, let $p in U$, and put $x_0 = phi(p)$. Suppose
  $0 < r < s < R$ and the closed radius-$R$ ball about $x_0$ is contained in $phi(U)$. In a half-space chart, use the intersection of each closed ball with $H^n$ in place of the closed ball.
  There is a smooth function $chi : M -> [0, 1]$ equal to $1$ on the inverse image
  of the closed radius-$r$ ball (relative to the chart model) and supported in the inverse image of the
  closed radius-$s$ ball, hence compactly supported in $U$.
] <dg-ch01-prop-chart-bump>

*Proof strategy.* Normalize the flat cutoff $h$ of @dg-ch01-ex-bump-rn into a smooth step function $eta$ transitioning from $0$ to $1$ over $[0, 1]$, then compose with a rescaled squared Euclidean distance inside the chart ball $phi(U)$.

#proof[
  With $h$ as in @dg-ch01-ex-bump-rn, set $eta(t) = h(t) / (h(t) + h(1 - t))$. Because $h(t) > 0$ for $t > 0$ and $h(t) = 0$ for $t <= 0$, the denominator is everywhere strictly positive, so $eta$ is smooth on $RR$, equals $0$ for $t <= 0$, and equals $1$ for $t >= 1$. On $U$ define
  $
    chi(q) = eta((s^2 - |phi(q) - x_0|^2) / (s^2 - r^2))
  $
  and extend it by zero off $U$. In a half-space chart, the same formula in Euclidean space gives a smooth extension near the chart boundary. It equals $1$ when $|phi(q) - x_0| <= r$ and
  vanishes when $|phi(q) - x_0| >= s$. Its support is contained in the inverse
  image of the relative closed radius-$s$ ball, a compact subset of $U$; thus $U$ and $M without op("supp")(chi)$ form an open cover on both pieces of which $chi$ is smooth.
]

#theorem("Smooth partitions of unity")[
  Let $M$ be a Hausdorff, second-countable smooth $n$-manifold with or without boundary, and let
  ${U_a}_(a in A)$ be an open cover. There is a locally finite family of
  smooth functions $rho_i : M -> [0, 1]$ subordinate to ${U_a}$ that sums to $1$:
  $
    &forall p in M, exists V "open with" p in V, \
    &quad {i : V inter op("supp")(rho_i) != emptyset} "is finite", \
    &forall i, exists a(i) in A, quad op("supp")(rho_i) subset.eq U_(a(i)), \
    &forall p in M, quad sum_i rho_i (p) = 1.
  $
  If a partition indexed by $A$ is needed, group the weights with the same $a(i)$; the union of their supports is closed by local finiteness and lies inside the corresponding $U_a$.
] <dg-ch01-thm-partition-unity>

*Proof strategy.* Use the locally finite precompact shrinkings from Part V and cover each compact shrunken set by finitely many pairs of nested chart balls. Give each pair a smooth cutoff and normalize their sum.

#proof[
  A manifold with or without boundary is locally compact, as each point has a compact neighborhood in a Euclidean or half-space chart. The shrinking theorem in #part-ref(<co3-thm-paracompact-lch>, [Part V, Chapter 1]) gives locally finite open sets $V_i$ with $op("cl")(V_i) subset.eq U_(a(i))$ and a cover by open sets $W_i$ with $op("cl")(W_i)$ compact and contained in $V_i$.
  Cover each $op("cl")(W_i)$ by finitely many smaller chart balls (relative to $H^n$ in a boundary chart), each paired with a larger concentric chart ball whose closure lies in $V_i$. By @dg-ch01-prop-chart-bump, take a smooth cutoff $beta_(i,j)$ for each pair, equal to $1$ on the smaller ball and supported in the larger one. The supports are locally finite because there are only finitely many for each $V_i$.
  Thus every point has a neighborhood on which the sum
  $
    S = sum_(i,j) beta_(i,j)
  $
  has only finitely many nonzero terms, making $S$ smooth; it is strictly positive everywhere because the smaller balls cover $M$. Set
  $rho_(i,j) = beta_(i,j) / S$. These functions are smooth and nonnegative, sum to $1$,
  and satisfy $op("supp")(rho_(i,j)) subset.eq V_i subset.eq U_(a(i))$, preserving local finiteness.
]

#reference-note[
  The topological input---paracompactness of a Hausdorff, second-countable
  locally Euclidean manifold and existence of locally finite shrinkings---is established in #part-ref(<co3-sec-paracompact>, [Part V, Chapter 1]).
  See also Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 2.
]

#example("A two-chart partition of unity on the circle")[
  Cover $S^1 subset.eq RR^2$ by $U_1 = S^1 without {(1, 0)}$ and $U_2 = S^1 without {(-1, 0)}$. Using the smooth cutoff $eta$ from @dg-ch01-prop-chart-bump, set $beta_1 (x, y) = eta(1 - 2x)$ on $S^1$ (zero for $x >= 1/2$ and equal to $1$ for $x <= 0$) and $beta_2 (x, y) = eta(1 + 2x)$ (zero for $x <= -1/2$ and equal to $1$ for $x >= 0$). Everywhere on $S^1$, $beta_1 + beta_2 >= 1$, so the normalized weights
  $
    rho_1 = beta_1 / (beta_1 + beta_2), quad rho_2 = beta_2 / (beta_1 + beta_2)
  $
  form an explicit smooth partition of unity subordinate to ${U_1, U_2}$.
] <dg-ex-s1-partition>

Partitions of unity turn local smooth constructions into global ones whenever the property of interest is preserved by nonnegative convex combinations.

#proposition("Patching local smooth sections")[
  Let $E -> M$ be a smooth vector bundle (for example $T M$, $T^* M$, or $T^r_s M$) and let $rho_i$ be a locally finite
  smooth partition of unity subordinate to an open cover, with $op("supp")(rho_i) subset.eq U_(a(i))$.
  If $s_i$ is a smooth section of $E$ over $U_(a(i))$, then extending each $rho_i s_i$ by zero off $U_(a(i))$ yields a global smooth section
  $
    s = sum_i rho_i s_i.
  $
] <dg-ch01-prop-patching>

#proof[
  Since each $rho_i$ is supported inside the open set $U_(a(i))$ where $s_i$ is
  defined, the product $rho_i s_i$ extends by zero smoothly across $M without op("supp")(rho_i)$. Each extended product has support contained in $op("supp")(rho_i)$, so
  the family is locally finite. Near each
  point the displayed sum is therefore a finite sum of smooth sections, hence smooth. If the
  local sections agree wherever both are defined, $sum_i rho_i = 1$ makes
  this sum their common value; otherwise it is a smooth weighted average.
]

Patching applies equally to functions, differential forms, connections, and tensor fields---and, as an optional forward signpost, powers the chartwise localization in the proof of Stokes' theorem in Chapter 3 (@dg-ch02-sec-stokes). Crucially, it constructs global Riemannian metrics on any smooth manifold.

#proposition("Existence of a smooth Riemannian metric")[
  Every finite-dimensional, Hausdorff, second-countable smooth manifold $M$
  admits a smooth symmetric covariant $2$-tensor $g$ such that
  $g_p (v, v) > 0$ for every $p in M$ and every nonzero $v in T_p M$.
] <dg-ch01-prop-global-metric>

#proof[
  Cover $M$ by coordinate charts $(U_i, phi_i)$ and choose a locally finite smooth partition of unity $(rho_i)$ subordinate to $(U_i)$ by @dg-ch01-thm-partition-unity. On each $U_i$, define a local symmetric $2$-tensor $g_i$ by pulling back the standard Euclidean inner product on $RR^n$ via $phi_i$, so $(g_i)_p (v, w) = D phi_i (v) dot D phi_i (w)$ is positive definite. By @dg-ch01-prop-patching, $g = sum_i rho_i g_i$ is a global smooth symmetric covariant $2$-tensor. At each $p in M$, all $rho_i (p) >= 0$ and at least one is strictly positive since $sum_i rho_i (p) = 1$, so for any nonzero $v in T_p M$, $g_p (v, v) = sum_i rho_i (p) (g_i)_p (v, v) > 0$.
]

The systematic geometry of Riemannian metrics---Levi-Civita connections, geodesics, and curvature---is developed in @dg-ch04-sec-metric and Chapters 5--6.

#remark("Continuous and smooth partitions")[
  Paracompactness gives continuous partitions of unity in the topological
  category, but their weighted sums need not be smooth. Smooth coordinate bumps
  provide smooth weights and hence preserve smoothness when local data are
  patched. Second countability enters specifically to guarantee
  paracompactness of a Hausdorff manifold; without it, non-paracompact manifolds such as the long line fail to admit partitions of unity.
]

== Tangent and cotangent spaces <dg-ch01-sec-tangent>

For an embedded surface in $RR^3$, the tangent plane at $p$ sits visibly inside ambient $RR^3$. An abstract manifold has no ambient space, and a naive velocity vector $(phi compose gamma)'(0) in RR^n$ changes under a chart transition by the Jacobian matrix $D(psi compose phi^(-1))$. At interior points, we make tangent vectors intrinsic in two equivalent ways: algebraically as *directional derivatives* (derivations on smooth functions), or geometrically as *equivalence classes of curves* having the same first-order contact in one (hence every) chart. On manifolds with boundary, the derivation definition continues to work unchanged up to $partial M$ via smooth half-space extensions.

#definition("Tangent vectors and the differential")[
  A *tangent vector* at $p in M$ is an $RR$-linear derivation
  $D : C^oo (M) -> RR$ satisfying the Leibniz rule
  $
    D(f g) = f(p) D(g) + g(p) D(f) quad (f, g in C^oo (M)).
  $
  At an *interior point* $p in M without partial M$ (in particular at every point when $partial M = emptyset$), this is equivalently an equivalence class $[gamma]$ of smooth two-sided curves $gamma : (-epsilon, epsilon) -> M$ with $gamma(0) = p$, where $gamma_1 ~ gamma_2$ when their coordinate velocities match in one (hence every) chart around $p$:
  $
    gamma_1 ~ gamma_2 &<=> exists (U, phi) "about" p, (phi compose gamma_1)'(0) = (phi compose gamma_2)'(0) \
      &<=> forall (U, phi) "about" p, (phi compose gamma_1)'(0) = (phi compose gamma_2)'(0),
  $
  acting on $f$ by $D_([gamma]) (f) = (f compose gamma)'(0)$. For a smooth map $f : M -> N$, its *differential* at $p$ is the linear map $dif f_p : T_p M -> T_(f(p)) N$ defined by
  $
    (dif f_p (D))(h) = D(h compose f) quad (h in C^oo (N)),
  $
  which coincides with $dif f_p ([gamma]) = [f compose gamma]$ whenever $p in M without partial M$ and $f(p) in N without partial N$.
] <dg-def-tangent>

#dgm-img("differential-geometry-chapters-ch01-smooth-structures-145")

Let us verify that derivations recover an $n$-dimensional vector space matching coordinate partial derivatives---both at interior points and at boundary points ($n >= 1$). First, if $c$ is a constant function equal to $1$, then $D(1) = D(1 dot 1) = 1 dot D(1) + 1 dot D(1) = 2 D(1)$, forcing $D(1) = 0$ and hence $D(c) = 0$ for every constant $c$. Second, using a smooth bump function (@dg-ch01-prop-chart-bump) equal to $1$ near $p$, $D(f)$ depends only on the values of $f$ in an arbitrarily small neighborhood of $p$. Inside a chart $(U, phi)$ with coordinates $x^i = phi^i$ (extending $f compose phi^(-1)$ to a smooth function $tilde(f)$ on an open ball around $phi(p)$ in $RR^n$ when $p in partial M$), first-order Taylor expansion with integral remainder on that ball restricts to
$
  f(x) = f(p) + sum_i (x^i - x^i (p)) g_i (x),
$
with $g_i (p) = ((partial tilde(f)) / (partial x^i))(phi(p))$ uniquely determined by continuity from the interior, proving that the coordinate derivations
$ partial_i|_p f := (partial tilde(f)) / (partial x^i) (phi(p)) $
form a basis of $T_p M$.

#remark("Tangent spaces at boundary points")[
  Two-sided curves $gamma : (-epsilon, epsilon) -> M$ fail to capture $T_p M$ when $p in partial M$: on $M = [0, oo)$ at $p = 0$, every smooth curve $gamma : (-epsilon, epsilon) -> [0, oo)$ with $gamma(0) = 0$ has a local minimum at $0$, forcing $gamma'(0) = 0$, whereas the derivation $f |-> tilde(f)'(0)$ (using a smooth extension to $(-delta, delta)$) is nonzero. (Even one-sided curves $[0, epsilon) -> M$ only reach the inward half-space $v^n >= 0$.) Defining $T_p M$ via derivations on smoothly extendable functions---equivalently via $T_(phi(p)) RR^n$ transformed by $D tilde(Phi)$ across overlaps---gives $dim T_p M = n$ at every boundary point $p in partial M$, including outward vectors such as $-partial_n|_p$ needed for Stokes' theorem (@dg-thm-stokes). By contrast, $partial M$ itself is a smooth $(n - 1)$-manifold without boundary (@dg-prop-boundary-smooth), so $dim T_p (partial M) = n - 1$; under the inclusion $iota : partial M arrow.hook M$, $dif iota_p$ embeds $T_p (partial M)$ as the $(n - 1)$-dimensional hyperplane $ker(dif x^n|_p) = op("span"){partial_1|_p, ..., partial_(n-1)|_p} subset.neq T_p M$.
] <dg-rem-boundary-tangent>

In this coordinate basis, any tangent vector expands as $v = sum_i v^i partial_i|_p$, and the differential of $f : M -> N$ acts by the Jacobian matrix $D(psi compose f compose phi^(-1))(phi(p))$. The multivariable chain rule yields the functorial composition and identity laws:
$ dif(g compose f)_p = dif g_(f(p)) compose dif f_p quad "and" quad dif("id"_M)_p = "id"_(T_p M). $
Assembling all tangent spaces gives the *tangent bundle* $T M = union.sq.big_(p in M) T_p M$. It carries a natural smooth manifold structure of dimension $2 n$ in which each chart $(U, phi)$ of $M$ induces a trivializing chart
$ Phi : union.sq.big_(p in U) T_p M -> phi(U) times RR^n, quad (p, v) |-> (phi(p), D phi_p (v)). $
On an overlap $U inter W$, the transition map is $(x, v) |-> ((psi compose phi^(-1))(x), D(psi compose phi^(-1))(x) v)$, which is smooth (when $partial M != emptyset$, the same charts $(phi(U) times RR^n)$ make $T M$ a smooth $2 n$-manifold with boundary $partial(T M) = union.sq.big_(p in partial M) T_p M$). Dually, the *cotangent space* $T_p^* M = op("Hom")_RR (T_p M, RR)$ has dual basis $dif x^i|_p$ satisfying $dif x^i|_p (partial_j|_p) = delta^i_j$, and the *cotangent bundle* $T^* M$ is the dual smooth rank-$n$ vector bundle.

#example("A coordinate differential and polar pullback")[
  For $f(x, y) = x^2 + y^2$ on $RR^2$, the coordinate differential is
  $dif f_(x,y) = 2x dif x + 2y dif y$; at $p = (3, 4)$, its pairing with a tangent vector
  $v = a partial_x + b partial_y$ is $dif f_p (v) = 6a + 8b$. On the punctured plane $RR^2 without {0}$, let $r = sqrt(x^2 + y^2)$. Then
  $
    dif r = (x dif x + y dif y) / r quad "and" quad dif theta = (-y dif x + x dif y) / r^2.
  $
  Notice a striking global phenomenon: no smooth single-valued angle function $theta : RR^2 without {0} -> RR$ exists globally, yet its differential $dif theta$ is a globally well-defined smooth $1$-form on $RR^2 without {0}$. Under the polar parametrization $F(r, theta) = (r cos theta, r sin theta)$, the differential maps $partial_r |-> cos theta partial_x + sin theta partial_y$ and $partial_theta |-> -r sin theta partial_x + r cos theta partial_y$.
] <dg-ex-coordinate-differential>

== Vector fields and tensors <dg-ch01-sec-tensors>

Varying a tangent vector smoothly from point to point gives a *smooth vector field*, that is, a smooth section $X : M -> T M$ assigning $X_p in T_p M$ to each $p in M$. In any chart, $X = sum_i X^i partial_i$ with smooth component functions $X^i$. A smooth vector field acts as a derivation $C^oo (M) -> C^oo (M)$ via $(X f)(p) = dif f_p (X_p) = X_p (f)$.

Composing two vector fields $X(Y f)$ as differential operators produces second derivatives and therefore fails the first-order Leibniz rule. Subtracting the reverse composition $Y(X f)$, however, cancels every second partial derivative by Clairaut--Schwarz symmetry (#part-ref(<ra-u03-sec-multivariable>, [Part VI, Chapter 3])) and restores a genuine smooth vector field.

#definition("Lie bracket of vector fields")[
  For smooth vector fields $X, Y$ on $M$, their *Lie bracket* $[X, Y]$ is the smooth vector field characterized as a derivation on $C^oo (M)$ by
  $
    [X, Y](f) = X(Y f) - Y(X f) quad (f in C^oo (M)).
  $
  In local coordinates, with $X = sum_i X^i partial_i$ and $Y = sum_j Y^j partial_j$,
  $
    [X, Y] = sum_(i, j) (X^i (partial_i Y^j) - Y^i (partial_i X^j)) partial_j.
  $
] <dg-def-lie-bracket>

#proposition("Properties and naturality of the Lie bracket")[
  The Lie bracket makes the space $frak(X)(M)$ of smooth vector fields a real Lie algebra: it is $RR$-bilinear, skew-symmetric ($[X, Y] = -[Y, X]$), and satisfies the Jacobi identity
  $
    [X, [Y, Z]] + [Y, [Z, X]] + [Z, [X, Y]] = 0.
  $
  Moreover, if $f : M -> N$ is smooth and vector fields $X, Y in frak(X)(M)$ are *$f$-related* to $X', Y' in frak(X)(N)$, then $[X, Y]$ is $f$-related to $[X', Y']$:
  $
    (forall p in M, quad dif f_p (X_p) = X'_(f(p)) and dif f_p (Y_p) = Y'_(f(p))) \
    ==> quad forall p in M, quad dif f_p ([X, Y]_p) = [X', Y']_(f(p)).
  $
] <dg-prop-lie-bracket>

*Proof strategy.* Verify the Leibniz rule for $[X, Y]$ by cancelling cross terms in $X(Y(g h)) - Y(X(g h))$ and coordinate second partials; establish naturality by applying $f$-relatedness $X(h compose f) = (X' h) compose f$ twice.

#proof[
  Expanding $X(Y(g h)) - Y(X(g h))$ by the Leibniz rule cancels the mixed terms $X(g) Y(h) + Y(g) X(h)$, leaving $g [X, Y](h) + h [X, Y](g)$; in coordinates, $partial_i partial_j f = partial_j partial_i f$ cancels all second derivatives of $f$, giving the stated smooth coordinate formula. Skew-symmetry is immediate, and the Jacobi identity follows by expanding all $12$ triple-composition terms $X(Y(Z f))$ and observing pairwise cancellation. For naturality, $f$-relatedness means $X(h compose f) = (X' h) compose f$ for every $h in C^oo (N)$. Applying this twice gives
  $
    dif f_p ([X, Y]_p)(h) &= X_p (Y(h compose f)) - Y_p (X(h compose f)) \
      &= X_p ((Y' h) compose f) - Y_p ((X' h) compose f) = ([X', Y']_(f(p)))(h).
  $
]

#example("Coordinate vector fields commute; scaling and rotation")[
  On any chart, coordinate basis fields commute: $[partial_i, partial_j] f = partial_i partial_j f - partial_j partial_i f = 0$. By contrast, on $RR^2$ let $X = x partial_x + y partial_y$ (radial scaling) and $Y = -y partial_x + x partial_y$ (infinitesimal rotation). Direct computation gives
  $
    [X, Y] &= (X(-y) - Y(x)) partial_x + (X(x) - Y(y)) partial_y \
           &= (-y + y) partial_x + (x - x) partial_y = 0,
  $
  reflecting that rotations and dilations commute, whereas $[partial_x, x partial_y] = partial_y != 0$. Chapter 7 will interpret $[X, Y]$ geometrically as the directional derivative $cal(L)_X Y$ along the flow of $X$.
] <dg-ex-lie-bracket>

Generalizing vectors (type $(1, 0)$), covectors (type $(0, 1)$), and inner products (type $(0, 2)$) produces multilinear fields at every point.

#definition("Tensor fields")[
  A *tensor of type $(r, s)$* at $p in M$ is a multilinear map
  $(T_p^* M)^r times (T_p M)^s -> RR$. A *smooth tensor field* of type $(r, s)$ is a
  smooth section of the tensor bundle $T^r_s M = (T M)^(times.o r) times.o (T^* M)^(times.o s)$. *Covariant* tensors
  ($r = 0$) accept tangent vector arguments; *contravariant* tensors ($s = 0$) accept
  covector arguments. Differential $k$-forms are alternating covariant $k$-tensors,
  sections of $Lambda^k T^* M$, and are developed systematically in Chapter 3.
] <dg-def-tensor-field>

Multilinearity and the chain rule force a rigid coordinate transformation law: under a change of coordinates $x |-> tilde(x)$, each contravariant index transforms by the Jacobian matrix $(partial tilde(x)^a) / (partial x^i)$ and each covariant index transforms by its inverse transpose $(partial x^j) / (partial tilde(x)^b)$. An arbitrary array of coordinate functions defines a genuine tensor field *if and only if* its components in overlapping charts satisfy this Jacobian transition law. For example, the naive Hessian matrix $(partial_i partial_j f)$ of a smooth function does *not* define a tensor field: under $x = phi(tilde(x))$, the chain rule adds $(partial^2 x^k) / (partial tilde(x)^a partial tilde(x)^b) partial_k f$, which can be nonzero when $dif f_p != 0$. At a critical point this extra term vanishes in every chart; a connection gives a tensorial Hessian also away from critical points (Chapter 3).

The Lean formalization below proves identity and composition closure for smooth maps (`ContMDiff`) in Mathlib. While our Core chapters work over finite-dimensional smooth manifolds without boundary (or with half-space boundary), Mathlib formulates `ContMDiff` more generally over arbitrary normed vector spaces `E, F`, arbitrary model-with-corners parameters `I, I'`, and arbitrary regularity `n : Natinfomega`.

#lean-source("lean/DifferentialGeometry/SmoothManifolds.lean", "dg-smooth")
#lean-snippet("/lean/DifferentialGeometry/SmoothManifolds.lean", "dg-smooth")

We have now turned a bare topological manifold into an analytic stage: smooth atlases make differentiability chart-independent, the constant-rank and regular-value theorems build embedded submanifolds from equations, partitions of unity glue local data into global objects such as Riemannian metrics, and tangent bundles with Lie brackets and tensor fields organize directional derivatives and multilinear maps.

#key-idea[
  A *smooth manifold* is a Hausdorff, second-countable space equipped with a maximal $C^oo$-compatible atlas. Smooth compatibility makes differentials $dif f_p$, tangent/cotangent bundles, the Lie bracket $[X, Y]$, and tensor fields intrinsic; paracompactness and flat Euclidean cutoffs provide *smooth partitions of unity* that patch local constructions into global ones. Chapter 2 now adds smooth group multiplication to this structure to study Lie groups and Lie algebras.
]

== Exercises <dg-ch01-sec-exercises>

#exercise("A rank computation")[
  For $F : RR^3 -> RR^2$, $F(x, y, z) = (x, y^2 + z^2)$, compute the rank of $dif F$ at every
  point. Identify the regular level sets and the singular values. Explain why
  the fiber over $(a, 0)$ is not a $1$-dimensional submanifold at $(a, 0, 0)$.
] <dg-exer-rank>

#exercise("A map that is not an embedding")[
  Let $alpha$ be irrational and consider $gamma : RR -> T^2$,
  $gamma(t) = (e^(i t), e^(i alpha t))$. Show that $gamma$ is an injective immersion and explain
  why its image is not an embedded submanifold with the subspace topology.
] <dg-exer-embedding>

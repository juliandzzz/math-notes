#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, key-idea, prerequisites, proof, proof-sketch, recall, lean-source
#import "/notes/parts/05-topology-homology/lib.typ": reading-guide
#import "/notes/common/lean.typ": lean-snippet
#import "/notes/common/diagrams.typ": dgm-img
#import "@preview/cetz:0.5.3" as cetz

= Topological Invariants and the Fundamental Group <co4-unit-topology>

In @co3-unit-topology, connectedness, cut points, compactness, and Hausdorff separation separated the line $RR$ from the circle $S^1$ and the closed interval $[0, 1]$ from $(0, 1)$. Yet those elementary properties stall on pairs such as the plane $RR^2$ and the punctured plane $RR^2 without {0}$: both are path-connected, non-compact, separable metric spaces, and removing any single point leaves both path-connected. Likewise, $S^1$ and the open cylinder $S^1 times (0, 1)$ have the same based loop classes even though one is compact and the other is not.

How can we capture the "holes" of a space by turning closed curves and continuous deformations into an algebraic invariant---one assigning a group to a based space and a homomorphism to every basepoint-preserving continuous map---so that non-isomorphic groups certify that two spaces cannot be continuously deformed into one another or homeomorphic? And once such an invariant is constructed, how do we compute it on circles, figure-eights, projective planes, and spheres, and at what dimension do one-dimensional loops stop seeing higher-dimensional holes?

#prerequisites[
  - *Formal Part II Core:* Categories, functors, and composition laws (#part-ref(<co2-unit-categories>, [Part II Chapter 1]), #part-ref(<co2-unit-functors>, [Chapter 2])).
  - *Formal Part IV Core:* Groups, subgroups, normal subgroups, quotient groups, homomorphisms, and group actions (#part-ref(<co3-unit-groups>, [Part IV Chapter 1])).
  - *Formal Part V Core (Chapters 1--2):* Open sets, continuity, homeomorphisms, the pasting lemma (@co3-prop-pasting), subspace/product/quotient topologies (@co3-sec-constructions), path-connectedness (@co3-def-path-connected), Hausdorff separation (@co3-def-separation), and compactness (@co3-def-compact-local); amalgamated free products $G ast_A H$ and their normal forms (@co3-lem-amalgamated-normal-form).
  - *Informal intuition (for motivation only):* Elastic deformation of rubber bands around punctures in the plane and integer turns in polar coordinates motivate path deformation and winding numbers without serving as proofs.
]

#reading-guide((
  ([Homotopy, deformation retracts], [Hatcher #("\u{00A7}")0], [@co4-u1-sec-homotopy]),
  ([Paths, loops, path homotopy], [Hatcher #("\u{00A7}")1.1], [@co4-u1-sec-pi1]),
  ([The fundamental group], [Hatcher #("\u{00A7}")1.1], [@co4-u1-sec-pi1]),
  ([Induced maps, homotopy invariance], [Hatcher #("\u{00A7}")1.1], [@co4-u1-sec-functor]),
  ([Covering spaces and lifting], [Hatcher #("\u{00A7}")1.3], [@co4-u1-sec-covering]),
  ([Classification of coverings], [Hatcher #("\u{00A7}")1.3], [@co4-u1-sec-covering]),
  ([The fundamental group of $S^1$], [Hatcher #("\u{00A7}")1.1], [@co4-u1-sec-circle]),
  ([Van Kampen's theorem, cell complexes], [Hatcher #("\u{00A7}")1.2], [@co4-u1-sec-vankampen]),
  ([Scope and limits of $pi_1$], [Hatcher #("\u{00A7}")1.2, #("\u{00A7}")1.B], [@co4-u1-sec-limits]),
))

== Homotopy and homotopy equivalence <co4-u1-sec-homotopy>

#recall("The pasting lemma and compactness")[
  By @co3-prop-pasting, two continuous maps on closed subsets covering a space $X$ that agree on their overlap glue to a continuous map on $X$. By @co3-def-compact-local and #part-ref(<co3-sec-compact>, [Heine--Borel in Part VI Chapter 2]), closed bounded intervals $[a, b]$ and rectangles $[a, b] times [c, d]$ are compact.
]

Two continuous maps between the same spaces may differ pointwise while still representing the same geometric placement---such as two loops winding once around a circle at different speeds. Continuous deformation turns that geometric sameness into an equivalence relation.

#definition("Homotopy, homotopy relative to a subspace")[
  Let $I = [0, 1]$ carry the subspace topology. A *homotopy* from $f : X -> Y$ to $g : X -> Y$ (written $f tilde.eq g$, with $H_t = H (-, t)$) is a continuous map $H : X times I -> Y$ interpolating between $f$ and $g$:
  $
    f tilde.eq g quad <=> quad &exists H : X times I -> Y "continuous", \
    &quad forall x in X, (H (x, 0) = f (x) and H (x, 1) = g (x)).
  $
  Given $A subset.eq X$, $f$ and $g$ are *homotopic relative to $A$* ($f tilde.eq g " rel " A$) if $H$ fixes $A$ for all times $t in I$:
  $
    f tilde.eq g " rel " A quad <=> quad &exists H : X times I -> Y "continuous", \
    &quad (forall x in X, H (x, 0) = f (x) and H (x, 1) = g (x)) \
    &quad and (forall a in A, forall t in I, H (a, t) = f (a) = g (a)).
  $
  A map $f : X -> Y$ is *null-homotopic* if $exists p in Y, f tilde.eq c_p$, where $c_p (x) = p$ is the constant map.
] <co4-u1-def-homotopy>

The clause "relative to $A$" anchors the family $H_t$ on $A$: without fixing endpoints $partial I = {0, 1}$, every path as a map from $I$ can contract to its starting point via $(s, t) |-> gamma ((1 - t) s)$. This need not remain a loop at intermediate times, so it does not show that every map $S^1 -> X$ is null-homotopic. The relation $tilde.eq$ is an equivalence relation on continuous maps $X -> Y$: constant homotopies $H (x, t) = f (x)$ and time reversal $H (x, 1 - t)$ give reflexivity and symmetry, and running $F : f tilde.eq g$ on $[0, 1/2]$ and $G : g tilde.eq h$ on $[1/2, 1]$ at double speed gives transitivity by the pasting lemma (@co3-prop-pasting) on $X times [0, 1/2]$ and $X times [1/2, 1]$. The same formulas work relative to $A$, defining the set $[X, Y]$ of homotopy classes.

#example("Linear homotopies and why fixing endpoints matters")[
  + If $Y$ is a convex subset of $RR^n$ (such as $RR^n$ itself, an open ball, or $I$), any two continuous maps $f, g : X -> Y$ are homotopic via the straight-line homotopy $H (x, t) = (1 - t) f (x) + t g (x)$, which stays in $Y$ by convexity and is continuous. If $f|_A = g|_A$, the same formula fixes $A$ pointwise, so $f tilde.eq g " rel " A$.
  + On $X = I$ and $Y = RR$, the constant map $f_0 (s) = 0$ and the identity $f_1 (s) = s$ are freely homotopic via $H (s, t) = t s$. Yet $f_0 tilde.eq f_1 " rel " {0, 1}$ is *impossible*, because any relative homotopy must satisfy $f_0 (1) = f_1 (1)$, whereas $0 != 1$.
] <co4-u1-ex-homotopy-rel>

Relaxing the demand that two maps be strict inverses up to equality to requiring that their composites merely deform to the identity gives a coarse equivalence of spaces.

#definition("Homotopy equivalence, retraction, contractible space")[
  A continuous map $f : X -> Y$ is a *homotopy equivalence* if it admits a continuous *homotopy inverse* $g : Y -> X$:
  $
    exists g : Y -> X "continuous", quad (g compose f tilde.eq 1_X and f compose g tilde.eq 1_Y),
  $
  and then $X$ and $Y$ are *homotopy equivalent*, written $X tilde.eq Y$. For $A subset.eq X$ with inclusion $i : A -> X$, a continuous map $r : X -> A$ is a *retraction* of $X$ onto $A$ if $r compose i = 1_A$, and $A$ is a *deformation retract* of $X$ if
  $
    r compose i = 1_A quad "and" quad i compose r tilde.eq 1_X " rel " A:
  $
  the deformation fixes $A$ pointwise and carries every point of $X$ into $A$. A space $X$ is *contractible* if $exists p in X, 1_X tilde.eq c_p$; then $X tilde.eq {p}$, since the maps between $X$ and ${p}$ compose to $c_p$ and $1_({p})$.
] <co4-u1-def-heq>

#example("Cylinder vs. circle: homotopy equivalence without homeomorphism")[
  For every convex $C subset RR^n$ and $p in C$, $H (x, t) = (1 - t) x + t p$ shows $1_C tilde.eq c_p$, so $RR^n$, balls, and intervals are contractible and path-connected. For a non-contractible comparison, let $X = S^1 times (0, 1)$ and $A = S^1 times {1/2} tilde.equiv S^1$, with inclusion $i : A -> X$ and retraction $r : X -> A$, $r (z, s) = (z, 1/2)$. Then $r compose i = 1_A$, while $H ((z, s), t) = (z, (1 - t) s + t / 2)$ is a homotopy from $1_X$ to $i compose r$ fixing $A$ pointwise. Thus $A$ is a deformation retract of the open cylinder and $X tilde.eq S^1$, even though no homeomorphism exists because $S^1$ is compact and $X$ is not.
] <co4-u1-ex-cylinder>

Homotopy equivalence is an equivalence relation on spaces because homotopies compose with continuous maps and reverse time; it is strictly coarser than homeomorphism, and the algebraic invariants constructed below respect this coarser relation.

== Paths and the fundamental group <co4-u1-sec-pi1>

#recall("Path-connectedness and group axioms")[
  A space $X$ is *path-connected* (@co3-def-path-connected) if any two points are joined by a continuous map $gamma : I -> X$. By #part-ref(<co3-unit-groups>, [Part IV Chapter 1]), a group requires a well-defined associative binary operation, a two-sided identity, and two-sided inverses.
]

To convert geometric loops in a space $X$ into elements of a group, we fix a basepoint $x_0 in X$ so that every pair of loops can be traversed one after the other, and identify loops that differ by endpoint-fixing deformation.

#definition("Paths, loops, path homotopy")[
  The term *path* is as in @co3-def-path-connected; it *joins* $gamma (0)$ to $gamma (1)$, its *endpoints*, and is a *loop based at* $x_0$ if $gamma (0) = gamma (1) = x_0$. A *based space* is a pair $(X, x_0)$. Two paths $gamma, gamma' : I -> X$ with the same endpoints are *path homotopic*, written $gamma tilde.eq gamma' " rel " partial I$, if they are homotopic relative to ${0, 1}$:
  $
    exists H : I times I -> X "continuous", forall s, t in I, \
    quad (H (s, 0) = gamma (s) and H (s, 1) = gamma' (s) \
    quad and H (0, t) = gamma (0) and H (1, t) = gamma (1)).
  $
  The path-homotopy class of $gamma$ is written $[gamma]$.
] <co4-u1-def-path>

Joining a path ending at $x_1$ to one starting at $x_1$ means running the first at double speed on $[0, 1/2]$ and the second at double speed on $[1/2, 1]$.

#definition("Concatenation, inverse path, constant path")[
  For a path $gamma$ from $x_0$ to $x_1$ and $delta$ from $x_1$ to $x_2$, the *concatenation* is the path

  $ (gamma dot delta) (s) = cases(gamma (2 s) &"if" 0 <= s <= 1/2, delta (2 s - 1) &"if" 1/2 <= s <= 1), $

  which is continuous by the pasting lemma and runs from $x_0$ to $x_2$. The *inverse* path is $overline(gamma) (s) = gamma (1 - s)$, from $x_1$ to $x_0$, and
  $c_(x_0)$ is the constant path at $x_0$. Concatenation need not be strictly associative and $gamma dot overline(gamma)$ need not be constant;
  both hold only up to path homotopy, and reparametrization is the only mechanism needed.
] <co4-u1-def-concatenation>

#example("Concatenation fails strict associativity on the nose")[
  Take three paths in $RR$: $alpha (s) = s$, $beta (s) = 1 + s$, and $gamma (s) = 2 + s$. In $(alpha dot beta) dot gamma$, $alpha$ runs on $[0, 1/4]$, $beta$ on $[1/4, 1/2]$, and $gamma$ on $[1/2, 1]$, so $((alpha dot beta) dot gamma)(1/4) = alpha (1) = 1$. In $alpha dot (beta dot gamma)$, $alpha$ runs on $[0, 1/2]$, $beta$ on $[1/2, 3/4]$, and $gamma$ on $[3/4, 1]$, so $(alpha dot (beta dot gamma))(1/4) = alpha (1/2) = 1/2 != 1$. Only after passing to path-homotopy classes can these two parameterizations become equal.
] <co4-u1-ex-nonassoc>

Because the interval $I$ is convex, any two increasing or non-monotonic continuous reparametrizations fixing ${0, 1}$ lie in the same path-homotopy class.

#lemma("Reparametrization")[
  Let $gamma : I -> X$ be a path and $u : I -> I$ continuous with $u (0) = 0$, $u (1) = 1$. Then
  $ gamma compose u tilde.eq gamma " rel " partial I. $
] <co4-u1-lem-reparam>

#proof[
  Put $H (s, t) = gamma ((1 - t) u (s) + t s)$. The argument is continuous in $(s, t)$ and lies in the convex set $I$, and
  $H (s, 0) = gamma (u (s))$, $H (s, 1) = gamma (s)$. At $s = 0$ the argument is $(1 - t) u (0) = 0$ for every $t$, and at
  $s = 1$ it is $(1 - t) + t = 1$.
] <co4-u1-proof-reparam>

#lemma("Concatenation respects path homotopy")[
  If $gamma_1 tilde.eq gamma'_1 " rel " partial I$ and $gamma_2 tilde.eq gamma'_2 " rel " partial I$ are paths with $gamma_1 (1) = gamma_2 (0)$, then
  $ gamma_1 dot gamma_2 tilde.eq gamma'_1 dot gamma'_2 " rel " partial I. $
] <co4-u1-lem-concat-homotopy>

#proof[
  For endpoint-fixing homotopies $F : gamma_1 tilde.eq gamma'_1$ and $G : gamma_2 tilde.eq gamma'_2$ define $K (s, t) = F (2 s, t)$ for $s <= 1/2$ and
  $K (s, t) = G (2 s - 1, t)$ for $s >= 1/2$. On the overlap $s = 1/2$ both branches equal $gamma_1 (1) = gamma_2 (0)$, since
  $F$ and $G$ are relative to the endpoints, so $K$ is continuous; at $t = 0$ and $t = 1$ it is $gamma_1 dot gamma_2$ and
  $gamma'_1 dot gamma'_2$, and on $s = 0$, $s = 1$ it does not depend on $t$.
] <co4-u1-proof-concat-homotopy>

*Proof strategy.* To turn path-homotopy classes of loops at $x_0$ into a group, @co4-u1-lem-concat-homotopy makes $[gamma] dot [delta] = [gamma dot delta]$ well defined, @co4-u1-lem-reparam absorbs the time-schedule mismatches of triple products and constant-loop padding, and pulling back $gamma$ along a shrinking family of subintervals contracts $gamma dot overline(gamma)$ to $c_(x_0)$.

#theorem("The fundamental group")[
  For a based space $(X, x_0)$ let $pi_1 (X, x_0)$ be the set of path classes of loops at $x_0$. Then $[gamma] dot [delta] = [gamma dot delta]$ is well defined, and $pi_1 (X, x_0)$ is a group with unit $[c_(x_0)]$ and inverses $[gamma]^(-1) = [overline(gamma)]$. It is trivial exactly when every loop at $x_0$ is null-homotopic relative to $partial I$:
  $
    pi_1 (X, x_0) = 1 quad <=> quad &forall gamma : I -> X "continuous", \
    &quad (gamma (0) = gamma (1) = x_0 ==> gamma tilde.eq c_(x_0) " rel " partial I).
  $
] <co4-u1-thm-pi1-group>

#proof[
  Well-definedness is @co4-u1-lem-concat-homotopy, and a concatenation of loops at $x_0$ is a loop at $x_0$.

  *Associativity.* The two triple products traverse $gamma, delta, epsilon$ in the same order, on $[0, 1/4]$, $[1/4, 1/2]$, $[1/2, 1]$
  and on $[0, 1/2]$, $[1/2, 3/4]$, $[3/4, 1]$. The piecewise-linear
  $ v (s) = cases(2 s &"if" s <= 1/4, s + 1/4 &"if" 1/4 <= s <= 1/2, (s + 1) / 2 &"if" 1/2 <= s <= 1) $
  is continuous and non-decreasing with $v (0) = 0$, $v (1) = 1$, and chasing the intervals shows
  $(gamma dot delta) dot epsilon = (gamma dot (delta dot epsilon)) compose v$, so @co4-u1-lem-reparam gives associativity.

  *Unit.* With $u (s) = op("min") (2 s, 1)$ and $u' (s) = op("max") (2 s - 1, 0)$, continuous with the required endpoint
  values, $gamma dot c_(x_0) = gamma compose u$ and $c_(x_0) dot gamma = gamma compose u'$, so @co4-u1-lem-reparam gives both unit laws.

  *Inverse.* Set $H (s, t) = gamma ((1 - t) 2 s)$ for $s <= 1/2$ and $H (s, t) = gamma ((1 - t) (2 - 2 s))$ for $s >= 1/2$. The
  branches agree at $s = 1/2$; on $s = 0$ and $s = 1$ the value is $gamma (0) = x_0$ for all $t$; and $H (s, 0)$ is
  $(gamma dot overline(gamma)) (s)$ while $H (s, 1) = x_0$. Hence $gamma dot overline(gamma) tilde.eq c_(x_0) " rel " partial I$, and replacing $gamma$ by
  $overline(gamma)$ gives $overline(gamma) dot gamma tilde.eq c_(x_0) " rel " partial I$.
] <co4-u1-proof-pi1-group>

A path-connected space with trivial fundamental group (equivalently, trivial $pi_1 (X, x_0)$ for one, hence every,
basepoint $x_0 in X$) is *simply connected*. Within a path component, changing the
basepoint along a path $h$ conjugates loops and induces an isomorphism whose dependence on $h$ is measured by inner
automorphisms.

*Proof strategy.* Sandwiching loops at $x_1$ between $h$ and $overline(h)$ converts them into loops at $x_0$; concatenation invariance and $overline(h) dot h tilde.eq c_(x_1)$ then yield homomorphicity and invertibility via $beta_(overline(h))$.

#proposition("Change of basepoint")[
  Let $h : I -> X$ be a path from $x_0$ to $x_1$. The formula
  $ beta_h ([gamma]) = [h dot gamma dot overline(h)] $
  defines a group isomorphism $beta_h : pi_1 (X, x_1) -> pi_1 (X, x_0)$, with $beta_(h') = beta_h$ whenever
  $h tilde.eq h' " rel " partial I$, and $beta_(overline(h)) = beta_h^(-1)$.
] <co4-u1-prop-basepoint>

#proof[
  The composite $h dot gamma dot overline(h)$ is a loop at $x_0$, depending on $gamma$ only through $[gamma]$ by
  @co4-u1-lem-concat-homotopy. For multiplicativity,
  $ beta_h ([gamma]) beta_h ([delta]) = [h dot gamma dot overline(h) dot h dot delta dot overline(h)] $
  and $overline(h) dot h tilde.eq c_(x_1) " rel " partial I$ by the inverse homotopy in @co4-u1-thm-pi1-group, whose formula also applies to paths; substituting that homotopy, licit by
  @co4-u1-lem-concat-homotopy, and re-bracketing by associativity turns the product into
  $[h dot (gamma dot delta) dot overline(h)] = beta_h ([gamma] [delta])$, and the same argument gives the inverse identities:
  $
    beta_(overline(h)) beta_h &= 1\
    &= beta_h beta_(overline(h)).
  $
  If $h tilde.eq h'$ relative to $partial I$, the composites are
  concatenations of pairwise path-homotopic paths.
] <co4-u1-proof-basepoint>

#example("Basepoint change and conjugation")[
  When $x_1 = x_0$, a path $h$ from $x_0$ to $x_0$ is itself a loop at $x_0$, and @co4-u1-prop-basepoint reads $beta_h ([gamma]) = [h] [gamma] [h]^(-1)$---an inner automorphism of $pi_1 (X, x_0)$. Consequently, two paths $h_1, h_2$ from $x_0$ to $x_1$ satisfy $beta_(h_1) = beta_(h_2)$ if and only if $[h_1 dot overline(h_2)]$ commutes with every element of $pi_1 (X, x_0)$. In a path-connected space one therefore writes $pi_1 (X)$ when only the isomorphism class is at stake; when $pi_1 (X, x_0)$ is abelian, conjugation is trivial, $beta_h$ is independent of $h$, and the groups at different basepoints are canonically identified by these path-induced isomorphisms.
] <co4-u1-ex-basepoint-conj>

== The fundamental group as a functor <co4-u1-sec-functor>

To compare two spaces via continuous maps---and to show that homotopy equivalent spaces have isomorphic fundamental groups---we promote $pi_1$ from an assignment on spaces to a functor on based spaces.

#definition("The induced homomorphism")[
  Let $f : (X, x_0) -> (Y, y_0)$ be continuous and basepoint-preserving, meaning $f (x_0) = y_0$. Since $f$ carries loops at $x_0$ to loops at $y_0$ and homotopies
  relative to $partial I$ to homotopies relative to $partial I$, the formula $f_* ([gamma]) = [f compose gamma]$ defines a
  function $pi_1 (X, x_0) -> pi_1 (Y, y_0)$, the *induced homomorphism*.
] <co4-u1-def-induced>

#theorem("Functoriality and homotopy invariance")[
  Let $f : (X, x_0) -> (Y, y_0)$ and $g : (Y, y_0) -> (Z, z_0)$ be continuous maps of based spaces. Then
  $(1_X)_* = 1_(pi_1 (X, x_0))$ and $(g compose f)_* = g_* compose f_*$. If $h : (X, x_0) -> (Y, y_0)$ is another continuous based map and $f tilde.eq h " rel " {x_0}$, then $f_* = h_*$.
  Consequently $pi_1$ is a functor from based spaces and based homotopy classes of maps to groups.
] <co4-u1-thm-functor>

#proof[
  Each $f_*$ is a homomorphism: postcomposition sends the constant loop to the constant loop and
  $f compose (gamma dot delta) = (f compose gamma) dot (f compose delta)$. For a loop $gamma$ at $x_0$ the functor laws are immediate:
  $[1_X compose gamma] = [gamma]$ and $[(g compose f) compose gamma] = [g compose (f compose gamma)]$. For homotopy invariance, let
  $H : f tilde.eq h " rel " {x_0}$, so
  $H (x_0, t) = f (x_0) = h (x_0)$ for all $t$, and put $K (s, t) = H (gamma (s), t)$. Then $K (s, 0) = f (gamma (s))$,
  $K (s, 1) = h (gamma (s))$, and $K (0, t) = K (1, t) = f (x_0)$ independently of $t$, so $K$ is a homotopy relative to
  $partial I$ from $f compose gamma$ to $h compose gamma$.
] <co4-u1-proof-functor>

#example("Retracts force injective induced maps")[
  Suppose $A subset X$ is a retract of $X$ via $r : X -> A$ ($r compose i = 1_A$) and $a_0 in A$. By @co4-u1-thm-functor, $r_* compose i_* = (r compose i)_* = 1_(pi_1 (A, a_0))$. Therefore $i_* : pi_1 (A, a_0) -> pi_1 (X, a_0)$ must be injective and $r_*$ must be surjective. In particular, if $pi_1 (X, a_0) = 1$ while $pi_1 (A, a_0) != 1$, no retraction $X -> A$ can exist.
] <co4-u1-ex-retract-functor>

General homotopy equivalences $f : X -> Y$ need not fix a basepoint during the homotopies $g compose f tilde.eq 1_X$ and $f compose g tilde.eq 1_Y$. Tracking the trajectory of the basepoint reduces free homotopies to the basepoint-change isomorphism of @co4-u1-prop-basepoint.

*Proof strategy.* Evaluating a free homotopy $H : f tilde.eq g$ on a loop $gamma$ produces a map on the square $I times I$ whose boundary reads $f compose gamma$, the basepoint path $lambda$, $(g compose gamma)^(-1)$, and $overline(lambda)$; contracting the convex square $I times I$ turns that boundary loop into a relation in $pi_1 (Y, f (x_0))$.

#lemma("Basepoints move along a homotopy")[
  Let $H : f tilde.eq g : X -> Y$, let $x_0 in X$ and $lambda (t) = H (x_0, t)$, a path from $f (x_0)$ to $g (x_0)$. Then for
  every loop $gamma$ at $x_0$,
  $ f_* ([gamma]) = beta_lambda (g_* ([gamma])). $
  the two induced maps differ by the
  change of basepoint along $lambda$.
] <co4-u1-lem-basepoint-homotopy>

#proof[
  Put $K (s, t) = H (gamma (s), t)$. Let $theta.alt$ be the boundary loop of the square starting at $(0, 0)$ and traversing its bottom, right, top, and left sides in order. It contracts to $(0, 0)$ by $Phi (u, t) = (1 - t) theta.alt (u)$, which stays in the square and fixes the starting point.
  Composing with $K$ shows that the loop $(f compose gamma) dot lambda dot overline(g compose gamma) dot overline(lambda)$ is trivial in $pi_1 (Y, f (x_0))$. Its last three paths, up to rebracketing, form the inverse of $lambda dot (g compose gamma) dot overline(lambda)$. Thus $f_* ([gamma]) = beta_lambda (g_* ([gamma]))$.
] <co4-u1-proof-basepoint-homotopy>

#corollary("Homotopy equivalences induce isomorphisms")[
  Let $f : X -> Y$ be a homotopy equivalence, $x_0 in X$ and $y_0 = f (x_0)$. Then
  $f_* : pi_1 (X, x_0) -> pi_1 (Y, y_0)$ is an isomorphism.
] <co4-u1-cor-heq-iso>

#proof[
  Let $g$ be a homotopy inverse and $x_1 = g (y_0)$. Write $F = f_*$ at $x_0$, $G = g_*$ at $y_0$, and $F_1 = f_*$ at $x_1$. The composite $G compose F$ is $(g compose f)_*$ at $x_0$, hence is a basepoint-change isomorphism by @co4-u1-lem-basepoint-homotopy applied to $g compose f tilde.eq 1_X$. The composite $F_1 compose G$ is $(f compose g)_*$ at $y_0$ and is an isomorphism for the same reason.
  The first composite makes $G$ surjective and the second makes $G$ injective. Hence $G$ is an isomorphism, and so is $F = G^(-1) compose (G compose F)$.
] <co4-u1-proof-heq-iso>

#corollary("The fundamental group of a contractible space is trivial")[
  If $X$ is contractible and $x_0 in X$, then $pi_1 (X, x_0) = 1$.
] <co4-u1-cor-contractible>

#proof[
  Take $p$ with $1_X tilde.eq c_p$. The map $r : X -> {p}$ and the inclusion $i : {p} -> X$ satisfy $i compose r = c_p tilde.eq 1_X$
  and $r compose i = 1_({p})$, so $X tilde.eq {p}$. A one-point space has one loop, the constant one, so
  $pi_1 ({p}, p) = 1$, and @co4-u1-cor-heq-iso gives $pi_1 (X, x_0) tilde.equiv 1$.
] <co4-u1-proof-contractible>

Hence $pi_1 (RR^n, 0) = 1$ and $pi_1 (C, p) = 1$ for every convex $C subset RR^n$, including $pi_1 (I, 0) = 1$. Combined
with @co4-u1-cor-heq-iso, this yields a negative obstruction: a space with nontrivial $pi_1$ is not contractible and
admits no deformation retraction onto a point.

== Covering spaces and lifting <co4-u1-sec-covering>

#recall("Connectedness, Hausdorff separation, and compactness")[
  A space $Z$ is *connected* (@co3-def-connected) precisely when its only clopen subsets are $emptyset$ and $Z$ (@co3-prop-connected-clopen). It is *Hausdorff* ($T_2$, @co3-def-separation) when distinct points have disjoint open neighborhoods. By @co3-def-compact-local, every open cover of the compact spaces $I$ and $I times I$ admits a finite subcover.
]

To compute $pi_1 (S^1)$ and prove that the loop around the circle is not null-homotopic, we unwrap the circle onto its universal cover $RR$ and track lifted paths.

#definition("Covering space")[
  A *covering space* of $(X, tau)$ is a continuous surjection $p : tilde(X) -> X$ such that every $x in X$ has an open neighborhood $U$ that is *evenly covered*: $p^(-1) (U)$ is a disjoint union of open *sheets* in $tilde(X)$, each mapped homeomorphically onto $U$ by $p$:
  $
    &forall x in X, exists U in tau "with" x in U, \
    &quad exists {V_alpha}_(alpha in A) "open in" tilde(X) "such that" \
    &quad p^(-1) (U) = union.big_(alpha in A) V_alpha, quad (forall alpha != beta, V_alpha inter V_beta = emptyset), \
    &quad "and" quad forall alpha in A, (p|_(V_alpha) : V_alpha -> U "is a homeomorphism").
  $
  Such a $U$ is *trivializing*. A *lift* of a continuous map $f : Z -> X$ is a continuous map $tilde(f) : Z -> tilde(X)$ with $p compose tilde(f) = f$.
] <co4-u1-def-covering>

Notice how much stronger "evenly covered" is than "locally a homeomorphism": every point must have a neighborhood whose *entire* preimage breaks cleanly into disjoint full-coverage sheets, with no dangling partial edges.

#example([Coverings of $S^1$ and $T^2$, and a non-covering local homeomorphism])[
  + The exponential map $p : RR -> S^1$, $p (t) = (cos 2 pi t, sin 2 pi t)$, is a covering: the open arc $S^1 without {-1}$ is evenly covered, its preimage being the disjoint union of the open intervals $(k - 1/2, k + 1/2)$ ($k in ZZ$), each mapped homeomorphically onto the arc; rotating the omitted point covers every $x in S^1$. Similarly, $p_n (z) = z^n$ ($n >= 1$) is an $n$-sheeted covering $S^1 -> S^1$, and $p times p : RR^2 -> S^1 times S^1$ covers the torus.
  + *Minimal counterexample:* Restrict $p$ to the open interval $(0, 2) -> S^1$. This map is still a surjective local homeomorphism, yet it is *not* a covering space: for any small open arc $U$ centered at $1 = p (1)$, $p^(-1) (U)$ consists of a whole interval around $1$ together with two truncated intervals $(0, epsilon)$ and $(2 - epsilon, 2)$, neither of which maps onto all of $U$. Correspondingly, the clockwise loop $s mapsto p (1/4 - s)$ does not lift from $1/4$ in $(0, 2)$: its unique lift in $RR$ reaches $0$ at $s = 1/4$.
] <co4-u1-ex-covering-circle>

*Proof strategy.* To show two lifts of $f : Z -> X$ agreeing at one point agree everywhere, compare the set $W = {z in Z : F (z) = G (z)}$ against trivializing sheets over $f (z)$: matching values stay equal across their shared sheet, while distinct values sit in disjoint sheets, proving $W$ is both open and closed in connected $Z$.

#lemma("Uniqueness of lifts")[
  Let $p : tilde(X) -> X$ be a covering, $Z$ connected, and $F, G : Z -> tilde(X)$ lifts of the same $f : Z -> X$.
  If $F (z_0) = G (z_0)$ for one $z_0 in Z$, then $F = G$.
] <co4-u1-lem-lift-unique>

#proof[
  The set $W = {z in Z | F (z) = G (z)}$ is nonempty and open: for $z in W$, take a trivializing $U$ around $f (z)$
  and the sheet $V$ containing $F (z) = G (z)$; on the neighborhood $F^(-1) (V) inter G^(-1) (V)$ both maps take
  values in $V$, where $p$ is injective, so $F = G$. Its complement is open too: if $F (z) != G (z)$, these distinct
  points of the fiber over $f (z)$ lie in distinct sheets $V_F$ and $V_G$ over a trivializing neighborhood $U$; the
  neighborhood $F^(-1) (V_F) inter G^(-1) (V_G)$ is disjoint from $W$. Thus $W$ is a nonempty clopen subset of the
  connected space $Z$, so $W = Z$.
] <co4-u1-proof-lift-unique>

*Proof strategy.* Because $I = [0, 1]$ is compact, an open cover by preimages of trivializing sets has a uniform mesh $1 / m$ such that every subinterval $[k / m, (k + 1) / m]$ lands inside a single trivializing neighborhood $U$, allowing the lift to be built inductively one local sheet inverse at a time.

#theorem("Path lifting")[
  Let $p : tilde(X) -> X$ be a covering, $gamma : I -> X$ a path and $tilde(x) in p^(-1) (gamma (0))$. Then there is exactly
  one lift $tilde(gamma) : I -> tilde(X)$ of $gamma$ with $tilde(gamma) (0) = tilde(x)$.
] <co4-u1-thm-path-lifting>

#proof[
  Uniqueness is @co4-u1-lem-lift-unique. For existence, for each $t in I$ choose a trivializing open set $U_t$ containing $gamma (t)$ and a relative interval $(t - r_t, t + r_t) inter I subset.eq gamma^(-1) (U_t)$ (with $r_t > 0$); by compactness of $I$ (@co3-def-compact-local), finitely many half-intervals $(t_j - r_(t_j) / 2, t_j + r_(t_j) / 2) inter I$ cover $I$. Put $delta = min_j r_(t_j) / 2 > 0$ and choose $m >= 1$ with $1 / m < delta$: any subinterval $[k / m, (k + 1) / m]$ has length less than $r_(t_j) / 2$, meets one of these half-intervals, and therefore lies inside $(t_j - r_(t_j), t_j + r_(t_j)) inter I subset.eq gamma^(-1) (U_(t_j))$.

  Suppose $tilde(gamma)$ is defined on $[0, k / m]$ with $tilde(gamma) (0) = tilde(x)$ and $p compose tilde(gamma) = gamma$. The image of $[k / m, (k + 1) / m]$ lies in a single trivializing $U$, and $tilde(gamma) (k / m)$ lies in a unique sheet $V$ over $U$; define $tilde(gamma)$ on $[k / m, (k + 1) / m]$ as $gamma$ composed with the inverse of the homeomorphism $V -> U$. This is continuous and agrees at $k / m$, so induction lifts $gamma$ to all of $I$.
] <co4-u1-proof-path-lifting>

*Proof strategy.* Subdivide the square into a finite grid of closed rectangles mapping into trivializing sets. Extend the given bottom-edge lift over one row at a time: on each lower edge, continuity forces the lift to stay in a single sheet, and path-lift uniqueness makes the two extensions agree on shared vertical edges.

#theorem("Homotopy lifting")[
  Let $p : tilde(X) -> X$ be a covering and $F : I times I -> X$ a homotopy with $F (0, t) = F (1, t) = x_0$ for all
  $t$. Given a lift $tilde(gamma)$ of $F (-, 0)$ there is exactly one lift $tilde(F) : I times I -> tilde(X)$ of $F$
  restricting to $tilde(gamma)$ on $I times {0}$.
] <co4-u1-thm-homotopy-lifting>

#proof[
  Choose a finite rectangular grid in $I times I$ fine enough that each closed rectangle maps by $F$ into a trivializing set. The compactness and half-radius argument from @co4-u1-thm-path-lifting applies to relative balls in the square; choose the cell diameters smaller than the resulting positive bound.
  Start with $tilde(gamma)$ on the bottom edge. Given a continuous lift along the bottom of a row, take a cell in that row and a trivializing set $U$ containing its image. The lifted bottom edge of the cell lies in $p^(-1) (U)$ and, being connected, lies in a single sheet $V$. On this closed cell define the lift as $F$ followed by the inverse of $p|_V$. It agrees with the given lift on that bottom edge.
  Adjacent cells in the row agree on their common vertical edge by path-lift uniqueness, since both lifts start at the same point on the bottom edge. Pasting gives a continuous lift on the row, supplying the next bottom edge. Repeating and pasting the finitely many rows gives $tilde(F)$ on the whole square. Any two lifts from the given bottom edge agree on each vertical path by uniqueness.
] <co4-u1-proof-homotopy-lifting>

A space is *locally path-connected* if each point has a basis of path-connected open neighborhoods. For a general based map from a path-connected, locally path-connected space $Y$, lift existence is governed by the subgroup image of $pi_1 (tilde(X), tilde(x)_0)$.

#theorem("The lifting criterion")[
  Let $p : (tilde(X), tilde(x)_0) -> (X, x_0)$ be a covering, let $Y$ be path-connected and
  locally path-connected, and let $f : (Y, y_0) -> (X, x_0)$ be continuous. Then $f$ lifts to
  $tilde(f) : (Y, y_0) -> (tilde(X), tilde(x)_0)$ if and only if the induced subgroups satisfy
  $ f_* (pi_1 (Y, y_0)) subset.eq p_* (pi_1 (tilde(X), tilde(x)_0)). $
] <co4-u1-thm-lifting-criterion>

#proof-sketch[
  Necessity is immediate from functoriality: $p compose tilde(f) = f$ gives $f_* = p_* compose tilde(f)_*$. For
  sufficiency one lifts paths $gamma$ from $y_0$ to $y$ via @co4-u1-thm-path-lifting and shows that the lifted endpoint depends only on $y$, comparing two
  paths $gamma_1, gamma_2$ through the loop $f compose (gamma_1 dot overline(gamma_2))$ and moving one lift onto the other via @co4-u1-thm-homotopy-lifting. The omitted technical steps---verifying path-endpoint independence from the subgroup hypothesis and checking continuity of $tilde(f)$ via local path-connectedness of $Y$---are proved in full in Hatcher #("\u{00A7}")1.3 (Lifting Properties); the case this chapter needs, $Y = S^1$, is done directly in @co4-u1-sec-circle.
] <co4-u1-proof-lifting-criterion>

A space is *semilocally simply connected* if each $x in X$ has an open neighborhood $U$ such that every loop in $U$ at $x$ is null-homotopic in $X$ (not necessarily in $U$).

#theorem("Classification of covering spaces (statement)")[
  Let $X$ be path-connected, locally path-connected and semilocally simply connected, with basepoint $x_0$. Sending a
  covering $p : (tilde(X), tilde(x)_0) -> (X, x_0)$ to the subgroup $p_* (pi_1 (tilde(X), tilde(x)_0))$ induces a
  bijection between connected basepointed coverings up to isomorphism over $X$ and subgroups of $pi_1 (X, x_0)$;
  without basepoints the objects are the conjugacy classes. The universal cover corresponds to the trivial subgroup, and
  the number of sheets over $H$ is the index of $H$.
] <co4-u1-thm-classification>

#proof-sketch[
  Granting a universal cover $p : tilde(X) -> X$ with chosen point $tilde(x)_0$ over $x_0$, its deck group identifies with $pi_1 (X, x_0)$. For $H <= pi_1 (X, x_0)$, restrict the deck action to $H$ and take $p_H : tilde(X) slash H -> X$, based at $tilde(x)_H = [tilde(x)_0]$; this is a connected covering. A loop lifts from $tilde(x)_0$ to the translate indexed by its homotopy class, closing in the quotient exactly when that class lies in $H$, so $(p_H)_* (pi_1 (tilde(X) slash H, tilde(x)_H)) = H$ and the fiber of $p_H$ consists of the $[pi_1 (X, x_0) : H]$ orbits of $H$ on the original fiber. The omitted steps---constructing the universal cover as path-homotopy classes from $x_0$ using semilocal simple connectivity, and proving that every connected covering is isomorphic over $X$ to one of the $p_H$ via #ref(<co4-u1-thm-lifting-criterion>)---are given in Hatcher #("\u{00A7}")1.3 (The Classification of Covering Spaces).
] <co4-u1-proof-classification-subgroup-cover>

#definition("Deck transformation")[
  A *deck transformation* of a covering $p : tilde(X) -> X$ is a homeomorphism $tau : tilde(X) -> tilde(X)$ with $p compose tau = p$; these form a group $op("Deck") (p)$ under composition, and $p$ is *regular* if $op("Deck") (p)$ acts transitively on each fiber:
  $
    op("Deck") (p) &= {tau : tilde(X) -> tilde(X) "homeomorphism" : p compose tau = p}, \
    p "is regular" &<=> forall x in X, forall y, z in p^(-1) ({x}), \
    &quad exists tau in op("Deck") (p), tau (y) = z.
  $
  For the cover attached to a normal subgroup $H$, $op("Deck") (p) tilde.equiv pi_1 (X, x_0) slash H$, so the deck group of the universal cover is $pi_1 (X, x_0)$.
] <co4-u1-def-deck>

#example([Classifying coverings of $S^1$ by subgroups of $ZZ$])[
  Since $pi_1 (S^1, 1) tilde.equiv ZZ$ (proved in @co4-u1-thm-winding), the subgroups of $ZZ$ are ${0}$ and $n ZZ$ ($n >= 1$), all normal because $ZZ$ is abelian:
  + ${0}$ corresponds to the universal cover $p : RR -> S^1$, whose deck group is $ZZ$ acting by integer translations $t mapsto t + k$; $RR$ is contractible, hence simply connected.
  + $n ZZ$ ($n >= 1$) corresponds to the $n$-sheeted cover $p_n (z) = z^n$ on $S^1 -> S^1$, with deck group $ZZ slash n ZZ$ acting by rotations by $n$-th roots of unity.
  + $ZZ$ ($n = 1$) corresponds to the trivial $1$-sheeted cover $"id" : S^1 -> S^1$.
] <co4-u1-ex-circle-covers>

== The fundamental group of the circle <co4-u1-sec-circle>

We now have every ingredient needed to compute the first nontrivial fundamental group directly from @co4-u1-thm-path-lifting and @co4-u1-thm-homotopy-lifting.

*Proof strategy.* Lift any loop $gamma$ at $1 in S^1$ uniquely along $p : RR -> S^1$ starting at $0$; because $p^(-1) (1) = ZZ$, the endpoint $w (gamma) = tilde(gamma) (1)$ is an integer. Homotopy lifting shows $w$ depends only on $[gamma]$, uniqueness of lifts shows concatenation adds endpoints, and the linear convexity of $RR$ contracts any loop with $w (gamma) = 0$ to the constant loop.

#theorem("The fundamental group of the circle")[
  Let $p : RR -> S^1$ be $p (t) = (cos 2 pi t, sin 2 pi t)$ and $1 = p (0)$. For a loop $gamma$ at $1$ let $tilde(gamma)$ be
  its unique lift with $tilde(gamma) (0) = 0$, and put $w (gamma) = tilde(gamma) (1) in ZZ$, the *winding number* of $gamma$. Then $w$
  depends only on the path class of $gamma$ and induces a group isomorphism $w : pi_1 (S^1, 1) -> ZZ$.
] <co4-u1-thm-winding>

#figure(
  cetz.canvas(length: 0.95cm, padding: 0.2, {
    import cetz.draw: *
    let ink = rgb("#294C60")
    let muted = rgb("#8A9BA8")
    let accent = rgb("#276678")

    // The lift runs along R from 0 to the endpoint n.
    line((-3.2, 1.2), (3.1, 1.2), stroke: muted + 0.8pt)
    line((-1.05, 1.2), (1.75, 1.2), stroke: accent + 1.5pt, mark: (end: ">"))
    line((-1.05, 1.05), (-1.05, 1.35), stroke: ink + 0.8pt)
    line((1.75, 1.05), (1.75, 1.35), stroke: ink + 0.8pt)
    content((-3.15, 1.58), [$RR$])
    content((0.32, 1.57), [$tilde(gamma)$])
    content((-1.05, 0.82), [$0$])
    content((1.75, 0.82), [$n in ZZ$])

    // The covering sends the initial lift point to the basepoint downstairs.
    line((-1.05, 1.02), (-1.05, -0.84), stroke: muted + 0.9pt, mark: (end: ">"))
    content((-0.78, 0.05), [$p$])
    circle((-1.85, -0.9), radius: 0.78, stroke: accent + 1.4pt, fill: none)
    circle((-1.07, -0.9), radius: 0.055, stroke: none, fill: ink)
    line((-1.03, -1.23), (-1.03, -1.02), stroke: accent + 1.2pt, mark: (end: ">"))
    content((-3.05, -0.9), [$S^1$])
    content((-2.3, -0.18), [$gamma$])
    content((-0.25, -0.9), [$x_0 = 1$])
  }),
  caption: [The covering $p(t) = (cos(2 pi t), sin(2 pi t))$ sends both endpoints of the lift to $x_0 = 1$. The loop $gamma$ closes downstairs, while its lift runs from $0$ to $n in ZZ$ and is generally nonclosed. The sketch shows $n > 0$; negative $n$ reverses direction, and the lift closes exactly when $n = 0$.],
)

#proof[
  $w (gamma)$ is an integer because $p (tilde(gamma) (1)) = gamma (1) = 1$ and $p^(-1) (1) = ZZ$. *Well defined.* For $F : gamma tilde.eq gamma' " rel " partial I$ let $tilde(F)$ be the lift of $F$ with
  $tilde(F) (-, 0) = tilde(gamma)$, which exists by @co4-u1-thm-homotopy-lifting. Since $F (0, t) = 1$ for all $t$, the
  path $tilde(F) (0, -)$ is a lift of the constant path at $1$ starting at $0$, hence constant by
  @co4-u1-lem-lift-unique; the same holds at $s = 1$. So $tilde(F) (1, -)$ is the constant path at $w (gamma)$, and
  evaluating at $t = 1$ gives $tilde(gamma)' (1) = w (gamma)$.

  *Additive.* For loops $gamma, delta$ at $1$ with lifts from $0$, set $eta (s) = tilde(gamma) (2 s)$ for $s <= 1/2$ and
  $eta (s) = tilde(gamma) (1) + tilde(delta) (2 s - 1)$ for $s >= 1/2$. The branches agree at $s = 1/2$ and $eta (0) = 0$, and
  since $p$ is $1$-periodic, $p (tilde(gamma) (1) + x) = p (x)$, so $p compose eta = gamma dot delta$. By uniqueness of lifts
  $eta$ is the lift of $gamma dot delta$ from $0$, and $eta (1) = tilde(gamma) (1) + tilde(delta) (1)$.

  *Injective.* If $w (gamma) = 0$ then $tilde(gamma)$ is a loop at $0$, and $H (s, t) = (1 - t) tilde(gamma) (s)$ is a homotopy to
  the constant path at $0$. Then $p compose H$ is a homotopy relative to $partial I$ from $gamma$ to the constant loop at
  $1$, so $[gamma] = 1$.

  *Surjective.* For $n in ZZ$ let $gamma_n (s) = p (n s)$; the path $s mapsto n s$ is a lift of $gamma_n$ from $0$ to $n$, so
  $ w ([gamma_n]) = n. $
] <co4-u1-proof-winding>

#example("A winding number computed from a lift")[
  Let $gamma (s) = p (3 s^2 + 2 s)$, a loop at $1$ since $3 + 2 = 5$ is an integer. The path $tilde(gamma) (s) = 3 s^2 + 2 s$ is
  a lift from $0$, so $w (gamma) = 5$, five turns at non-constant speed. The formula
  $gamma_t (s) = p ((1 - t) (3 s^2 + 2 s) + 5 t s)$ has exponent $(1 - t) 5 + 5 t = 5$ at $s = 1$ for every $t$, so each
  $gamma_t$ is a loop at $1$ and $gamma$ is path-homotopic to the constant-speed loop $gamma_5$, as @co4-u1-thm-winding predicts.
] <co4-u1-ex-winding>

The Lean snippet below verifies four statements from mathlib: that a continuous map induces
a homomorphism of fundamental groups at every basepoint; the two functor laws for the fundamental *groupoid* functor
$pi$, whose vertex group is $pi_1$ (no law is stated separately for the induced monoid homomorphisms); that
$pi_1 (S^1) tilde.equiv op("Multiplicative") ZZ$, the integers being written multiplicatively; and that the loop
$t mapsto n (t p) + x$ of $RR slash p ZZ$ has winding number $n$, so every integer occurs. Van Kampen's theorem, the
classification of covering spaces and the higher homotopy groups are not formalized, and stay informal here.

#lean-source("/lean/TopologyAndHomology/HomotopyAndFundamentalGroup.lean", "co4-pi1")
#lean-snippet("/lean/TopologyAndHomology/HomotopyAndFundamentalGroup.lean", "co4-pi1")

#example("The punctured plane")[
  The map $r (x) = x slash norm(x)$ retracts $RR^2 without {0}$ onto $S^1$, and $H (x, t) = (1 - t) x + t r (x)$ is
  continuous there because $norm(x) > 0$; it fixes $S^1$ pointwise, so $S^1$ is a deformation retract, and
  @co4-u1-cor-heq-iso with @co4-u1-thm-winding gives $pi_1 (RR^2 without {0}, 1) tilde.equiv ZZ$, generated by the unit circle.
  The punctured plane is therefore neither contractible nor homeomorphic to the plane ($pi_1 (RR^2) = 1$ by @co4-u1-cor-contractible), answering our opening question: the invariant separates what elementary point-set topology does not.
] <co4-u1-ex-punctured-plane>

== Van Kampen's theorem <co4-u1-sec-vankampen>

#recall("Amalgamated free products and normal forms")[
  In @co3-lem-amalgamated-normal-form, given group homomorphisms $i_U : A -> G$ and $i_V : A -> H$, the *amalgamated free product* $G ast_A H$ is the pushout of $G <- A -> H$ in $op("Grp")$: it is generated by $G$ and $H$ subject to identifying $i_U (omega) = i_V (omega)$ for every $omega in A$.
]

When a space $X$ is glued from two open pieces $U$ and $V$ meeting in a path-connected intersection, its fundamental group is the corresponding algebraic pushout of groups.

#theorem("Van Kampen")[
  Let $X = U union V$ with $U$, $V$ open, path-connected, and containing the basepoint $x_0$, and suppose
  $U inter V$ is path-connected. Write $i_U$, $i_V$ for the inclusions of $U inter V$ into $U$, $V$ and $j_U$, $j_V$ for
  those of $U$, $V$ into $X$. Then $Phi : pi_1 (U, x_0) ast pi_1 (V, x_0) -> pi_1 (X, x_0)$, induced by $j_U$ and
  $j_V$, is surjective with kernel the normal subgroup generated by the elements
  $(i_U)_* (omega) dot ((i_V)_* (omega))^(-1)$ in $pi_1 (U, x_0) ast pi_1 (V, x_0)$ for $omega in pi_1 (U inter V, x_0)$. Hence
  $pi_1 (X, x_0)$ is the amalgamated free product of $pi_1 (U, x_0)$ and $pi_1 (V, x_0)$ over
  $pi_1 (U inter V, x_0)$:

  $ pi_1 (X, x_0) tilde.equiv pi_1 (U, x_0) ast_(pi_1 (U inter V, x_0)) pi_1 (V, x_0) $
] <co4-u1-thm-vankampen>

#proof-sketch[
  Surjectivity: a loop in $X$ has compact domain, so a Lebesgue number argument splits its parameter interval into
  subintervals each mapped into $U$ or into $V$; inserting paths in the path-connected intersection between consecutive pieces writes the loop as a product of loops lying wholly in $U$ or wholly in $V$. For injectivity, take a null-homotopy square $I times I -> X$ for a word in the kernel. Compactness and a Lebesgue number subdivide $I times I$ into small rectangles each mapping into $U$ or $V$. Choosing paths from the grid vertices to $x_0$ (inside $U inter V$ on shared boundaries), the boundary loop of each rectangle is trivial in $pi_1 (U)$ or $pi_1 (V)$, while edges shared by $U$- and $V$-rectangles identify via the amalgamation relations. The omitted verification---checking that multiplying the grid-cell words cancels all interior edges and preserves the word in $pi_1 (U) ast_(pi_1 (U inter V)) pi_1 (V)$---is the grid-subdivision argument of Hatcher #("\u{00A7}")1.2 (The van Kampen Theorem).
] <co4-u1-proof-vankampen>

Openness in @co4-u1-thm-vankampen permits the Lebesgue-number subdivision, and path-connectedness of $U inter V$ supplies connecting paths back to $x_0$.

#example("Why the intersection must be path-connected")[
  Cover $S^1$ by two overlapping open arcs $U = S^1 without {1}$ and $V = S^1 without {-1}$, both containing $x_0 = i$. Both $U$ and $V$ are open and homeomorphic to open intervals, hence contractible with $pi_1 (U, i) = pi_1 (V, i) = 1$. Yet $U inter V$ consists of two disjoint open arcs (upper and lower semicircles) and is *not* path-connected. Van Kampen's formula $1 ast 1 = 1$ fails completely because $pi_1 (S^1, i) tilde.equiv ZZ != 1$: without a path inside $U inter V$ linking the two intersection components, a loop traversing both arcs cannot be factored as a product of loops in $U$ and $V$.
] <co4-u1-ex-disconnected-intersection>

#corollary("The wedge of two circles")[
  For the wedge $S^1 or S^1$ of two circles at $x_0$, $pi_1 (S^1 or S^1, x_0) tilde.equiv ZZ ast ZZ$, the free group on two
  generators.
] <co4-u1-cor-wedge>

#proof[
  Let $U$ be one circle with a small open arc of the other and $V$ the other circle with a small open arc of the first,
  arranged so that $U union V = X$ and $U inter V$ is a contractible open tree around the wedge point. Each deformation retracts onto its circle, so
  $pi_1 (U) tilde.equiv pi_1 (V) tilde.equiv ZZ$ by @co4-u1-cor-heq-iso, while $U inter V$ is contractible. Van Kampen with trivial
  amalgamation gives $ZZ ast ZZ$.
] <co4-u1-proof-wedge>

#example([Graphs and the real projective plane $op("RP")^2$])[
  + *Connected finite graphs:* Contracting a maximal spanning tree $T$ (which is contractible and has $V - 1$ edges) to a single vertex retains the $E - (V - 1) = E - V + 1$ edges outside $T$, turning each into a loop at the collapsed vertex. Thus $G tilde.eq G slash T$ is homotopy equivalent to a wedge of $E - V + 1$ circles (equivalently, applying @co4-u1-thm-vankampen iteratively as each remaining edge is attached to $T$), and @co4-u1-cor-wedge gives $pi_1 (G) tilde.equiv F_(E - V + 1)$ (Hatcher #("\u{00A7}")1.2, Applications to Cell Complexes).
  + *Real projective plane $op("RP")^2$:* Build $op("RP")^2$ by gluing a closed $2$-disk $D^2$ to a M#("\u{00F6}")bius band $M$ along their boundary circles via a *homeomorphism* $phi : partial D^2 ->^(tilde.equiv) partial M$. Let $U$ be the open interior of $D^2$ slightly thickened past the boundary into $M$ (deformation retracts onto $D^2$, so $pi_1 (U) = 1$), and let $V$ be the open M#("\u{00F6}")bius band ($V tilde.eq S^1_"core"$ via deformation retraction $r$ onto its central core circle, so $pi_1 (V) tilde.equiv ZZ$ with generator $a$). Their intersection $U inter V tilde.eq S^1 times (0, 1)$ is the open collar on the M#("\u{00F6}")bius-band side of the glued boundary circle $partial D^2 tilde.equiv partial M$, so $pi_1 (U inter V) tilde.equiv ZZ$ with generator $omega$.
  #dgm-img("part5-core-ch03-rp2-circles")
  Here the degree-$2$ map is *not* the gluing homeomorphism $phi$, but the composite $partial M arrow.r.hook M ->^(r) S^1_"core"$, which winds the boundary circle twice around the distinct central core circle $S^1_"core"$. Hence $(i_V)_* (omega) = 2 a$, while $(i_U)_* (omega) = 0$ because $partial D^2$ bounds inside $D^2$. (Gluing $partial D^2$ to $partial M$ by a degree-$2$ map instead would compose to degree $4$ on $S^1_"core"$ and yield $ZZ \/ 4 ZZ$.) By @co4-u1-thm-vankampen, $pi_1 (op("RP")^2) tilde.equiv (1 ast ZZ) \/ chevron.l 2 a chevron.r tilde.equiv ZZ \/ 2 ZZ$.
] <co4-u1-ex-graphs-rp2>

== What the invariant sees, and what it does not <co4-u1-sec-limits>

While $pi_1$ distinguishes $RR^2$ from $RR^2 without {0}$, a circle from a figure-eight, and a disk from $op("RP")^2$, its one-dimensional nature makes it blind to higher-dimensional cavities.

#proposition("Spheres are simply connected")[
  For $n >= 2$ and any basepoint $x_0$, $pi_1 (S^n, x_0) = 1$; in particular
  $ pi_1 (S^2) tilde.equiv pi_1 (S^3) tilde.equiv 1. $
] <co4-u1-prop-spheres>

#proof[
  For $n >= 2$ the sphere is the union of the open complements of two poles distinct from $x_0$, each homeomorphic to
  $RR^n$ and hence contractible; their intersection is $RR^n without {0}$, which retracts onto $S^(n - 1)$ as in
  @co4-u1-ex-punctured-plane and is path-connected. Van Kampen with both groups trivial gives the claim.
] <co4-u1-proof-spheres>

That $S^2$ and $S^3$ are not homotopy equivalent is *not* proved here: $H_2 (S^2) tilde.equiv ZZ$ and $H_2 (S^3) = 0$, a homotopy
equivalence induces an isomorphism on $H_2$, and both facts belong to @co4-unit-homology. Nor does $pi_1$ see higher-dimensional factors in products:
$pi_1 (S^1 times S^2) tilde.equiv ZZ tilde.equiv pi_1 (S^1)$, since $pi_1$ of a product is the product of the factors and $pi_1 (S^2) = 1$
(@co4-u1-prop-spheres); yet the projection $S^1 times S^2 -> S^1$ is *not* a homotopy equivalence, since
$H_2 (S^1 times S^2) tilde.equiv ZZ$ while $H_2 (S^1) = 0$. Isomorphic fundamental groups therefore imply neither homotopy equivalence nor homeomorphism. In this last example an elementary distinction also works: removing any two distinct points disconnects $S^1$, but leaves $S^1 times S^2$ path-connected. Indeed, choose a point $q in S^2$ not among the removed points' second coordinates. Each sphere fiber with at most two points removed is path-connected, so every remaining point can reach the untouched circle $S^1 times {q}$.
What $pi_1$ determines is the homotopy type of connected graphs: collapsing a maximal tree leaves a wedge of circles, one per edge outside the tree. In the finite case their number is $E - V + 1$ (Hatcher #("\u{00A7}")1.2, #("\u{00A7}")1.B for $K (G, 1)$).

== Connections <co4-u1-sec-connections>

*With point-set topology.* Local path-connectedness enters the lifting criterion, and semilocal simple connectivity enters the classification; the latter fails on the Hawaiian earring. Compactness of $I$ enters as a Lebesgue number in @co4-u1-thm-path-lifting, the pasting lemma in every
concatenation argument of @co4-u1-sec-pi1.

*With functors.* The three laws of @co4-u1-thm-functor are the functor axioms of #part-ref(<co2-unit-functors>, [Part II Chapter 2]), verified for $pi_1$ on based
homotopy classes; passing to homotopy classes is itself a functor, so $pi_1$ factors through the homotopy category, and
that factorization is homotopy invariance.

*With homology and Lie theory.* @co4-unit-homology constructs $H_n$, abelian in every degree where $pi_1$ is not, and
notes the degree-one comparison $H_1 (X) tilde.equiv pi_1 (X, x_0)^"ab"$ for a path-connected based space $(X, x_0)$ (Hatcher #("\u{00A7}")2.A): homology is the abelian shadow of $pi_1$, and Mayer--Vietoris is its analogue of van
Kampen. #part-ref(<co4-unit-connections>, [Part IX Chapter 9, "Connecting the Structures: Comparison and Formalization"]) treats Lie groups, whose connected covers are again Lie groups: the fundamental group of a
connected Lie group is abelian, and the universal cover carries the Lie structure of $G$. Finally, #note-ref(<p10-note-galois>, [Part X's Extended Note on Grothendieck's Galois theory]) unifies the subgroup--covering correspondence for finite covers with field Galois theory inside a single categorical equivalence $cal(C) tilde.equiv op("FinSet")_(pi_1 (cal(C), F))$.

Returning to our opening puzzles, the fundamental group settles the one-dimensional problems cleanly: $pi_1 (RR^2 without {0}) tilde.equiv ZZ != 1 = pi_1 (RR^2)$ separates the punctured plane from the plane, and $pi_1 (S^1 times (0, 1)) tilde.equiv pi_1 (S^1) tilde.equiv ZZ$ reflects their shared homotopy type despite differing in compactness. At the same time, @co4-u1-prop-spheres shows where loops stall---every sphere $S^n$ for $n >= 2$ has $pi_1 = 1$, forcing @co4-unit-homology to replace non-abelian loops by chains of higher-dimensional simplices.

#key-idea[
  The *fundamental group* $pi_1 (X, x_0)$ turns based loops modulo endpoint-fixing homotopy into a functor from based spaces to groups, preserved up to basepoint conjugation by every homotopy equivalence. Covering-space lifting computes $pi_1 (S^1, 1) tilde.equiv ZZ$, while van Kampen's theorem reduces glued decompositions with path-connected overlap to amalgamated free products---separating one-dimensional holes completely, yet vanishing on $S^n$ for all $n >= 2$.
]

== Exercises <co4-u1-sec-exercises>

#exercise("Reparametrization and the group axioms (foundational)")[
  (a) Show that paths differing by a continuous reparametrization with fixed endpoints are path-homotopic, and deduce
  that $gamma dot c$ and $c dot gamma$ are path-homotopic to $gamma$. (b) Using the map $v$ from the proof of
  @co4-u1-thm-pi1-group, show $[(gamma dot delta) dot epsilon] = [gamma dot (delta dot epsilon)]$. (c) Deduce that $pi_1 (X, x_0)$ is a group
  without quoting the theorem.
] <co4-u1-exer-foundational>

#exercise("Contractible and non-contractible")[
  (a) Show that a retract of a contractible space is contractible. (b) Show that $RR^2 without {0}$ is not
  contractible, and that no continuous map $D^2 -> S^1$ restricts to the identity on $S^1$: the disk does not retract onto its
  boundary. (c) Show that $pi_1 (X times Y, (x_0, y_0)) tilde.equiv pi_1 (X, x_0) times pi_1 (Y, y_0)$.
] <co4-u1-exer-contractible>

#exercise("Conjugacy and basepoints")[
  Let $X$ be path-connected and $x_0, x_1 in X$. (a) Show that $beta_h$ of @co4-u1-prop-basepoint is an isomorphism.
  (b) Show that if $pi_1 (X, x_0)$ is abelian then $beta_h$ is independent of $h$, so $pi_1 (X)$ is unbased. (c) Show
  that the isomorphism is not canonical when the group is not abelian, by examining $X = S^1 or S^1$.
] <co4-u1-exer-basepoint>

#exercise("Lifts of loops")[
  Let $p : (tilde(X), tilde(x)_0) -> (X, x_0)$ be a covering. Show that a loop $gamma$ at $x_0$ lifts to a loop at
  $tilde(x)_0$ if and only if $[gamma] in p_* (pi_1 (tilde(X), tilde(x)_0))$, and deduce that $p_n (z) = z^n$ is not the
  universal cover of $S^1$ for $n >= 2$.
] <co4-u1-exer-lifting>

#exercise("Winding numbers under covering maps")[
  Let $p_n : S^1 -> S^1$ be $z mapsto z^n$. (a) Compute $(p_n)_* : pi_1 (S^1, 1) -> pi_1 (S^1, 1)$ and show it is
  multiplication by $n$. (b) Show that $p_n$ is not null-homotopic for $n >= 1$, and that $p_n$ and $p_m$ are not
  homotopic for $n != m$.
] <co4-u1-exer-winding-cover>

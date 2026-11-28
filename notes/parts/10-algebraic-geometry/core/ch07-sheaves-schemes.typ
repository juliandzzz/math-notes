#import "/notes/common/template.typ": (
  definition, example, exercise, key-idea, lemma, prerequisites, proof, proof-sketch, proposition, recall, reference-note, remark, theorem,
  pdf-math-align, pdf-math-break,
)
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/10-algebraic-geometry/lib.typ": reading-guide

#let dirlim = $limits(op("lim"))_(arrow.r)$

= Sheaves, Locally Ringed Spaces, and Affine Schemes <ag-unit-schemes>

In Chapter 6, the Strong Nullstellensatz (@ag-c6-thm-strong) established an exact dictionary between affine algebraic sets in
$k^n$ and radical ideals of $k[x_1, dots, x_n]$---provided the base field $k$ is algebraically closed. Two geometric limitations
immediately appeared (@ag-c6-rem-scope). First, passing to zero sets erases multiplicity and tangency: in $k[x]$, the distinct ideals $(x)$ and
$(x^2)$ share the same zero locus $V(x) = V(x^2) = {0}$, so $I(V(J)) = sqrt(J)$ collapses $k[x] slash (x^2)$ onto
$k[x] slash (x)$ (compare @ag-c1-ex-dual-numbers). Second, classical point sets break down over fields
that are not algebraically closed---for example, $x^2 + 1 = 0$ has no solution in $RR^1$---and offer no geometric home at all for arithmetic rings such
as $ZZ$.

Replacing $k^n$ with the prime spectrum $upright("Spec")(R)$ (@ag-c1-def-spectrum) supplies points for every commutative unital ring, including
non-closed points such as $(0)$ in $upright("Spec")(ZZ)$ (@ag-c1-ex-spec-z). Yet topology alone still cannot tell $upright("Spec")(k)$ apart from
$upright("Spec")(k[epsilon] slash (epsilon^2))$: both are one-point spaces. How do we attach to each open
subset $U subset.eq upright("Spec")(R)$ a ring of functions that restricts coherently to smaller opens, retains nilpotents and arithmetic
denominators, and localizes cleanly at every point---so that geometric maps match unital ring homomorphisms (@ag-c6-prop-pullback) and affine pieces
glue into global spaces? Throughout this chapter, rings are commutative and unital (with the zero ring permitted when inverting a nilpotent forces
$1 = 0$), and ring homomorphisms preserve $1$.

#prerequisites[
  - *Formal Part X Core:* Prime spectra $upright("Spec")(R)$, Zariski closed sets $V(I)$, and principal opens $D(f)$ (@ag-c1-def-spectrum,
    @ag-c1-prop-zariski-basics, @ag-c1-thm-prime-intersection, @ag-c1-ex-spec-z, @ag-c1-ex-dual-numbers); localization $S^(-1)R$, its universal
    property, and prime correspondence (@ag-c2-def-localization, @ag-c2-thm-localization-universal, @ag-c2-thm-prime-correspondence); local rings,
    localization
    $R_p$ at a prime ideal, and residue fields (@ag-c2-def-local-ring, @ag-c2-thm-prime-local); and classical algebraic sets
    and pullbacks (@ag-c6-thm-strong, @ag-c6-prop-pullback, @ag-c6-rem-scope).
  - *Formal topological and categorical background:* Topological spaces, open bases, continuity, and quotient topologies from Part V,
    #part-ref(<co3-unit-topology>, [Chapter 1, Metric and Topological Spaces]), and directed colimits from Part II,
    #part-ref(<co2-sec-directed-colimits>, [Chapter 4, Limits and Colimits]) (specialized explicitly to rings inline in @ag-c7-sec-stalks).
  - *Informal intuition (for motivation only):* Continuous functions on open subsets of $RR$, smooth coordinate charts, and first-order Taylor
    approximations $f(a + h) approx f(a) + f'(a) h$ motivate definitions and examples and are never used inside Core proofs.
]

#reading-guide((
  (
    [Presheaves, sheaves, and sheafification],
    [Stacks Project, *Sheaves on Spaces*, Ch. 6, #("\u{00A7}")#("\u{00A7}")3, 7, 17; Vakil, *The Rising Sea* (21 Oct 2025), #("\u{00A7}")#("\u{00A7}")2.2--2.5],
    [@ag-c7-def-sheaf],
  ),
  (
    [Stalks, germs, and local rings],
    [Stacks Project, Ch. 6, #("\u{00A7}")#("\u{00A7}")11, 25; Ch. 26, #("\u{00A7}")2; Vakil, #("\u{00A7}")#("\u{00A7}")2.4--2.5, 4.1],
    [@ag-c7-thm-stalk],
  ),
  (
    [Structure sheaf and affine schemes],
    [Stacks Project, Ch. 26, #("\u{00A7}")#("\u{00A7}")5--6, 9; Vakil, #("\u{00A7}")#("\u{00A7}")4.1, 4.3],
    [@ag-c7-def-structure-sheaf],
  ),
  (
    [Affine maps and scheme gluing],
    [Stacks Project, Ch. 26, #("\u{00A7}")#("\u{00A7}")6, 14; Ch. 6, #("\u{00A7}")#("\u{00A7}")17, 25; Vakil, #("\u{00A7}")#("\u{00A7}")2.2--2.5, 4.1--4.4],
    [@ag-c7-thm-gluing],
  ),
))

== Presheaves, Sheaves, and Local Gluing <ag-c7-sec-sheaves>

On an abstract topological space $X$ without ambient coordinates, we cannot define a "regular function" by a polynomial formula. Instead, we
axiomatize how rings of functions behave across open subsets of $X$. As an informal guide, consider the ring $C^0(U)$ of continuous
real-valued functions on each open subset $U subset.eq RR$. Restricting a function from $U$ to a smaller open $V subset.eq U$ gives a unital ring
homomorphism $C^0(U) -> C^0(V)$, and two local-to-global features hold because continuity is local: two functions on $U$ that agree on every member
$U_i$ of an open cover agree on
$U$, and continuous functions $s_i in C^0(U_i)$ matching on every overlap $U_i inter U_j$ patch into a unique continuous
function on $U$.

Both properties can fail for superficially similar assignments. On open subsets of $RR$, the ring
$C^0_b (U)$ of *bounded* continuous functions supports restriction and detects equality locally, yet gluing
fails on $RR = union.big_(n=1)^infinity (-n, n)$: the functions $s_n (x) = x$ agree on overlaps without coming from any bounded function on $RR$.
Conversely, assigning the constant ring $RR$ to every nonempty open set fails gluing on $U = (0, 1) union (2, 3)$: choosing $0$ on $(0, 1)$ and $1$
on $(2, 3)$ is vacuously compatible on the empty overlap, yet no single constant produces both.

#definition("Presheaf and sheaf of rings")[
  Let $X$ be a topological space. A *presheaf of rings* $cal(O)$ on $X$ assigns to each open subset
  $U subset.eq X$ a commutative unital ring $cal(O)(U)$ (also written $Gamma(U, cal(O))$, whose elements are
  *sections* over $U$), and to each open inclusion $V subset.eq U$ a unital ring homomorphism
  $rho_(U, V) : cal(O)(U) -> cal(O)(V)$ (the *restriction map*, written $s |-> s|_V$), satisfying
  $rho_(U, U) = upright("id")_(cal(O)(U))$ and $rho_(V, W) compose rho_(U, V) = rho_(U, W)$ for all open
  $W subset.eq V subset.eq U$.

  A presheaf $cal(O)$ is a *sheaf* if for every open $U subset.eq X$ and every open cover
  $U = union.big_(i in I) U_i$, the following two axioms hold:
  + *Locality (uniqueness):* If $s, t in cal(O)(U)$ agree on every $U_i$, then $s = t$:
    $ forall s, t in cal(O)(U), quad ((forall i in I, rho_(U, U_i)(s) = rho_(U, U_i)(t)) ==> s = t). $
  + *Gluing (existence):* Compatible local sections $s_i in cal(O)(U_i)$ glue to a section on $U$:
    $
      forall (s_i)_(i in I) in product_(i in I) cal(O)(U_i), \
      quad ((forall i, j in I, rho_(U_i, U_i inter U_j)(s_i) = rho_(U_j, U_i inter U_j)(s_j)) \
      ==> exists s in cal(O)(U), forall i in I, rho_(U, U_i)(s) = s_i).
    $
] <ag-c7-def-sheaf>

Because each $rho_(U, U_i)$ is a ring homomorphism, locality is equivalent to requiring that a section
$s in cal(O)(U)$ restricting to $0$ on every $U_i$ must equal $0$; whenever gluing produces a section $s$,
locality guarantees $s$ is *unique*. Moreover, applying locality to the empty cover
$emptyset = union.big_(i in emptyset) U_i$ ($I = emptyset$) forces every pair $s, t in cal(O)(emptyset)$ to
satisfy the condition vacuously, so $s = t$ and $cal(O)(emptyset) = {0}$ (the zero ring, where $1 = 0$) is mandatory for every sheaf.

#example("Sheaves versus presheaves that fail an axiom")[
  + *Locally constant functions (a sheaf):* Fix a commutative unital ring $A$ and assign to each open
    $U subset.eq X$ the ring $cal(O)(U)$ of locally constant functions $U -> A$ under pointwise operations
    and ordinary restriction. On $U = emptyset$, the unique empty function gives $cal(O)(emptyset) = {0}$. Locality holds pointwise, and patched
    functions remain locally constant.
  + *Constant presheaf (gluing fails on disconnected opens):* On $X = RR$, set $cal(F)(emptyset) = {0}$ and
    $cal(F)(U) = RR$ for nonempty open $U$, with identity restrictions. Locality holds, yet $0$ on $(0, 1)$
    and $1$ on $(2, 3)$ agree vacuously on the empty overlap and cannot glue on $(0, 1) union (2, 3)$.
  + *Bounded continuous functions (gluing fails on infinite covers):* As seen above, $C^0_b$ on $RR$ satisfies locality, while $s_n (x)
    = x$ on $(-n, n)$ fails to glue globally.
  + *A finite presheaf failing locality:* On $X = {a, b}$ with the discrete topology, define
    $cal(G)(X) = RR^3$, $cal(G)({a}) = cal(G)({b}) = RR$, and $cal(G)(emptyset) = {0}$, with
    $rho_(X, {a})(x, y, z) = x$ and $rho_(X, {b})(x, y, z) = z$. Then $(0, 1, 0) in cal(G)(X)$ restricts to
    $0$ on both ${a}$ and ${b}$, violating locality.
] <ag-c7-ex-presheaves>

On $upright("Spec")(R)$, arbitrary open sets $U$ need not be of the form $D(f)$, whereas the principal opens
$D(f)$ form a basis containing $D(1) = upright("Spec")(R)$ and closed under finite intersections
($D(f) inter D(g) = D(f g)$, @ag-c1-prop-zariski-basics). Given any open basis $cal(B)$ on a space $X$ that is closed under finite intersections, a
*sheaf on the basis $cal(B)$* assigns rings $cal(O)(B)$ and transitive restrictions for $B' subset.eq B$ in $cal(B)$ satisfying locality and gluing
for every cover
$B = union.big_(i in I) B_i$ with $B_i in cal(B)$. A standard theorem extends any sheaf on such a basis
uniquely (up to unique isomorphism) to a sheaf on all open sets $U subset.eq X$, whose sections are compatible families
$(s_B)_(B in cal(B), B subset.eq U)$. We prove the basis-sheaf property on
$D(f) |-> R_f$ in full in @ag-c7-sec-structure-sheaf and cite this basis-extension theorem in the
reference note at the end of the chapter.

== Direct Limits, Stalks, and Germs <ag-c7-sec-stalks>

To capture the behavior of sections near a single point $p in X$, we identify two sections whenever they agree on some open neighborhood of $p$.
Shrinking from $U$ to $V subset.eq U$ maps
$cal(O)(U) -> cal(O)(V)$ *forward*, so the algebraic operation assembling these local rings is a directed
colimit (#part-ref(<co2-def-directed-colimit>, [Part II, Chapter 4])). For completeness, we specialize that construction explicitly to rings directly from sets and equivalence relations.

#definition("Directed poset and directed system of rings")[
  A *directed partially ordered set* (or *directed poset*) is a nonempty set $I$ with a partial order $<=$
  in which every pair of elements has an upper bound:
  $ I != emptyset, quad forall i, j in I, exists k in I, quad (i <= k and j <= k). $
  A *directed system of rings* over $(I, <=)$ consists of a commutative unital ring $R_i$ for each $i in I$
  and a unital ring homomorphism $phi_(i j) : R_i -> R_j$ for $i <= j$, satisfying
  $ forall i in I, phi_(i i) = upright("id")_(R_i), quad forall i <= j <= k, phi_(j k) compose phi_(i j) = phi_(i k). $
] <ag-c7-def-directed-system>

Given a directed system $(R_i, phi_(i j))$ over $(I, <=)$, form the disjoint union
$ D = union.sq.big_(i in I) R_i = {(i, x) : i in I, x in R_i}, $
and define $(i, x) ~ (j, y)$ if there exists $k in I$ with $i <= k$, $j <= k$, and
$phi_(i k)(x) = phi_(j k)(y)$ ("eventually equal"). Write $R = D slash (~)$, denote the class of $(i, x)$
by $[i, x]$, and set $iota_i : R_i -> R$, $x |-> [i, x]$. Fixing any $i_0 in I$, define operations on $R$ by choosing an upper bound $k >= i, j$ and
setting
$
  [i, x] + [j, y] #pdf-math-align = [k, phi_(i k)(x) + phi_(j k)(y)], quad #pdf-math-break
  [i, x] dot [j, y] #pdf-math-align = [k, phi_(i k)(x) phi_(j k)(y)], quad #pdf-math-break
  0 #pdf-math-align = [i_0, 0], quad 1 = [i_0, 1].
$

#lemma("Direct limit of a directed system of rings")[
  Let $(R_i, phi_(i j))$ be a directed system of commutative unital rings over $(I, <=)$.
  + The relation $~$ is an equivalence relation on $union.sq.big_(i in I) R_i$.
  + The operations $+$, $dot$, $0$, and $1$ above are independent of $i_0$, $k$, and representatives, making $R = dirlim_(i in I) R_i$ a commutative
    unital ring, the *direct limit* of the system.
  + Each $iota_i : R_i -> R$ is a unital ring homomorphism with $iota_j compose phi_(i j) = iota_i$ for
    $i <= j$.
  + *(Universal property)* Every compatible family $(psi_i : R_i -> A)_(i in I)$ factors uniquely through $R$:
    $
      forall A, forall (psi_i : R_i -> A)_(i in I), \
      quad ((forall i <= j, psi_j compose phi_(i j) = psi_i) ==> exists! psi : R -> A, forall i in I, psi compose iota_i = psi_i).
    $
] <ag-c7-lem-direct-limit>

*Proof strategy.* Directedness moves any finite collection of indices to a common upper bound, where the transition cocycle law $phi_(k m) compose
phi_(i k) = phi_(i m)$ turns eventual equality into equality inside a single ring $R_m$. Compatibility of the $psi_i$ then lets $psi([i, x]) = psi_i
(x)$ descend uniquely to the quotient.

#proof[
  *Equivalence relation.* Reflexivity ($k = i$) and symmetry are immediate. For transitivity, if
  $(i, x) ~ (j, y)$ via $k_1 >= i, j$ and $(j, y) ~ (l, z)$ via $k_2 >= j, l$, choose $m >= k_1, k_2$
  by directedness. Then
  $
    phi_(i m)(x) &= phi_(k_1 m)(phi_(i k_1)(x)) = phi_(k_1 m)(phi_(j k_1)(y)) \
    &= phi_(j m)(y) = phi_(k_2 m)(phi_(j k_2)(y)) = phi_(k_2 m)(phi_(l k_2)(z)) = phi_(l m)(z),
  $
  giving $(i, x) ~ (l, z)$.

  *Well-defined ring operations.* For two upper bounds $k, k' >= i, j$, pick $m >= k, k'$; since
  $phi_(k m)$ and $phi_(k' m)$ are homomorphisms,
  $
    phi_(k m)(phi_(i k)(x) + phi_(j k)(y)) = phi_(i m)(x) + phi_(j m)(y) = phi_(k' m)(phi_(i k')(x) + phi_(j k')(y)).
  $
  If $(i, x) ~ (i', x')$ via $u >= i, i'$ and $(j, y) ~ (j', y')$ via $v >= j, j'$, choosing
  $m >= u, v$ yields $phi_(i m)(x) = phi_(i' m)(x')$ and $phi_(j m)(y) = phi_(j' m)(y')$, so
  $[m, phi_(i m)(x) + phi_(j m)(y)] = [m, phi_(i' m)(x') + phi_(j' m)(y')]$. Multiplication works
  identically, and picking $m >= i_0, i_1$ shows $[i_0, 0] = [i_1, 0]$ and $[i_0, 1] = [i_1, 1]$ because transition maps preserve $0$ and $1$. Any
  ring law for finitely many classes lifts to a common upper bound $m$ where the ring axioms of
  $R_m$ hold.

  *Canonical maps and universal property.* Taking $k = i$ shows $iota_i$ is a unital ring homomorphism, and for $i <= j$ the equality $phi_(i j)(x)
  = phi_(i j)(x)$ at $j$ gives $[i, x] = [j, phi_(i j)(x)]$, i.e., $iota_j compose phi_(i j) = iota_i$. Given compatible maps $psi_i : R_i -> A$,
  define
  $psi([i, x]) = psi_i (x)$. If $(i, x) ~ (j, y)$ via $k >= i, j$, then
  $psi_i (x) = psi_k (phi_(i k)(x)) = psi_k (phi_(j k)(y)) = psi_j (y)$, so $psi$ is well-defined.
  Evaluating sums, products, and $1$ at a common upper bound proves $psi$ is a unital ring homomorphism, and $psi compose iota_i = psi_i$ makes it
  unique.
]

For a presheaf $cal(O)$ on $X$ and $p in X$, let $cal(N)_p = {U subset.eq X : U "open", p in U}$ ordered by *reverse inclusion*: $U <= V$ means $V
subset.eq U$. Since $U, V in cal(N)_p$ implies
$U inter V in cal(N)_p$ with $U <= U inter V$ and $V <= U inter V$, $(cal(N)_p, <=)$ is a directed poset,
and the rings $cal(O)(U)$ with restriction maps form a directed system.

#definition("Stalk and germ")[
  Let $p in X$ and let $cal(O)$ be a presheaf of rings on $X$. The *stalk* $cal(O)_(X, p)$ (also written
  $cal(O)_p$) is the direct limit
  $ cal(O)_(X, p) = dirlim_(p in U) cal(O)(U) $
  over all open neighborhoods of $p$ ordered by reverse inclusion. An element of $cal(O)_(X, p)$ is a *germ* at $p$, denoted
  $[(U, s)]$ or $s_p$ for a section $s in cal(O)(U)$ with $p in U$.
] <ag-c7-def-stalk>

Two sections $(U, s)$ and $(V, t)$ represent the same germ at $p$ iff they agree on some open neighborhood
$W subset.eq U inter V$ of $p$; sums and products of germs are computed by restricting to $U inter V$. When
$cal(O)$ is a sheaf, germs determine sections completely: if $s in cal(O)(U)$ has $s_p = 0$ for every
$p in U$, each $p$ has an open neighborhood $W_p subset.eq U$ with $s|_(W_p) = 0$, so locality forces
$s = 0$ on $U$.

#example("Germs of rational and continuous functions at a point")[
  + *Rational functions on $RR$:* Let $cal(O)(U)$ be the ring of rational functions $p(x)/q(x)$ ($p, q in RR[x]$) with $q(a) != 0$ for all $a in U$.
    At $p = 0$, $1/(x - 1)$ and $(x + 1)/(x^2 - 1)$ represent the same germ on $(-1, 1)$, whereas
    $1/x$ has no germ at $0$. The direct limit identifies
    $cal(O)_(RR, 0)$ with the local ring $RR[x]_((x)) = {p(x)/q(x) : q(0) != 0}$.
  + *Continuous functions on $RR$ (informal analogy):* For the sheaf $C^0$, two functions share a germ at $p$ iff they agree on some
    $(p - delta, p + delta)$. Thus $|x|$ and $x$ share a germ at $p = 1$ (agreeing on
    $(0, infinity)$) but have *distinct* germs at $p = 0$. Moreover, $C^0_(RR, 0)$ is a local ring whose
    maximal ideal is ${f_0 : f(0) = 0}$: whenever $f(0) != 0$, continuity gives a neighborhood
    $(-delta, delta)$ where $f != 0$, making $1/f$ a continuous section there.
] <ag-c7-ex-germs>

== The Structure Sheaf of an Affine Spectrum <ag-c7-sec-structure-sheaf>

We now equip $upright("Spec")(R)$ with a sheaf of rings whose sections on each principal open $D(f)$ are the localization
$R_f$.

#recall("Principal opens and localization")[
  By @ag-c1-def-spectrum and @ag-c1-prop-zariski-basics, $D(f) = {p in upright("Spec")(R) : f in.not p}$ satisfies $D(1) = upright("Spec")(R)$,
  $D(0) = emptyset$, and $D(f) inter D(g) = D(f g)$, forming a basis of $upright("Spec")(R)$. By @ag-c2-def-localization, $R_f = {1, f, f^2,
  dots}^(-1) R$ inverts powers of $f$, with the convention $R_f = {0}$ when $f$ is nilpotent (matching $D(f) = emptyset$).
]

Viewing $a in R$ as assigning to each prime $p$ its residue $a mod p in R slash p$, every $p in D(f)$ has
$f mod p != 0$, so fractions $a/f^n in R_f$ can be evaluated everywhere on $D(f)$. Thus on $R = k[t]$,
removing the origin $(t)$ leaves $D(t)$ with sections $k[t, t^(-1)]$; on $R = ZZ$ and a prime integer $p$, removing $(p)$ leaves $D(p)$ with
sections $ZZ[1/p]$ (rationals whose denominators are powers of
$p$---distinguished from the prime localization $ZZ_((p))$ at $(p)$).

To make restrictions depend only on open inclusions, note that by @ag-c1-thm-prime-intersection,
$ D(g) subset.eq D(f) <==> V((f)) subset.eq V((g)) <==> g in sqrt((f)), $
so $g^m = u f$ for some $m >= 1$ and $u in R$. Since $g$ is a unit in $R_g$, $f$ becomes a unit in $R_g$ with inverse $u/g^m$. By
@ag-c2-thm-localization-universal, the localization map $R -> R_g$ factors through a unique unital homomorphism
$ rho_(D(f), D(g)) : R_f -> R_g, quad a/f^n |-> (a u^n)/g^(m n). $
Uniqueness in @ag-c2-thm-localization-universal makes these restrictions functorial and ensures that whenever $D(f) = D(g)$, the two restriction
maps are inverse canonical isomorphisms.

#lemma("Algebraic characterization of principal-open covers")[
  Let $f in R$ and let $(g_i)_(i in I)$ be elements of $R$ with $D(f) subset.eq union.big_(i in I) D(g_i)$. Then there exist
  $N >= 1$ and finitely many indices $i_1, dots, i_r in I$ such that
  $f^N in (g_(i_1), dots, g_(i_r))$. Consequently, $D(f) subset.eq union.big_(k=1)^r D(g_(i_k))$; in
  particular, every $D(f)$ is quasi-compact.
] <ag-c7-lem-principal-cover>

#proof[
  Taking complements in $upright("Spec")(R)$ turns $D(f) subset.eq union.big_(i in I) D(g_i)$ into
  $ V((g_i : i in I)) = inter.big_(i in I) V((g_i)) subset.eq V((f)). $
  By @ag-c1-thm-prime-intersection, $f in sqrt((g_i : i in I))$, so $f^N = sum_(k=1)^r c_k g_(i_k)$ for some $N >= 1$, indices
  $i_1, dots, i_r in I$, and $c_k in R$ (with empty sum $0$ if $r = 0$). Thus
  $f^N in (g_(i_1), dots, g_(i_r))$, and any $p in D(f)$ omits $f^N$ and hence omits at least one
  $g_(i_k)$, giving $D(f) subset.eq union.big_(k=1)^r D(g_(i_k))$.
]

#example("Sections and gluing on the integer spectrum")[
  Before proving the general sheaf axiom on $upright("Spec")(R)$, test gluing on $upright("Spec")(ZZ)$ covered
  by $D(2) = upright("Spec")(ZZ) without {(2)}$ and $D(3) = upright("Spec")(ZZ) without {(3)}$ (a cover
  since $1 = (-1) dot 2 + 1 dot 3$). Their rings of sections are $ZZ[1/2]$ and $ZZ[1/3]$, overlapping on
  $D(6) = D(2) inter D(3)$ with ring $ZZ[1/6]$---all inside the common fraction field $QQ$. Compatibility on
  $D(6)$ means agreeing in $ZZ[1/6]$, so gluable pairs $(s_2, s_3)$ are precisely elements of
  $ZZ[1/2] inter ZZ[1/3] = ZZ$: writing $s_2 = a / 2^N$ and $s_3 = b / 3^N$ with a common exponent $N >= 1$,
  equality in $QQ$ gives $3^N a = 2^N b$ in $ZZ$ directly. Because $gcd(2^N, 3^N) = 1$, B#("\u{00E9}")zout's identity
  $c_1 2^N + c_2 3^N = 1$ yields $s = c_1 a + c_2 b in ZZ$, satisfying $2^N s = a$ and $3^N s = b$ (e.g.,
  $7$ on $D(2)$ and $7$ on $D(3)$ glue to $7 in ZZ$, whereas $1/2$ and $1/3$ disagree in $ZZ[1/6]$).

  Why does the general proof below require one more exponent $M$? An arbitrary commutative ring $R$ need not
  embed into a common fraction field: equality of $a_k / h_k^N$ and $a_l / h_l^N$ in $R_(h_k h_l)$ only
  provides a torsion-clearing witness $(h_k h_l)^(m_(k l)) (h_l^N a_k - h_k^N a_l) = 0$ in $R$, forcing us
  to absorb $M = max m_(k l)$ into $P = M + N$ and $b_k = h_k^M a_k$ before applying $1 = sum_k c_k h_k^P$.
] <ag-c7-ex-spec-z-sheaf>

Quasi-compactness reduces any principal-open cover to a finite cover, allowing us to check both sheaf axioms on the basis
$D(f)$ by clearing finitely many denominators.

#proposition("The sheaf axiom holds on principal opens")[
  For every $f in R$ and every cover $D(f) = union.big_(i in I) D(g_i)$ by principal opens, the assignment
  $D(h) |-> R_h$ with canonical restriction maps satisfies locality and gluing:
  + If $s in R_f$ maps to $0$ in $R_(g_i)$ for all $i in I$, then $s = 0$ in $R_f$.
  + If $(s_i)_(i in I)$ with $s_i in R_(g_i)$ satisfies that $s_i$ and $s_j$ have equal images in
    $R_(g_i g_j)$ for all $i, j in I$, then there exists $s in R_f$ restricting to $s_i$ in $R_(g_i)$ for
    every $i in I$.
] <ag-c7-prop-structure-sheaf>

*Proof strategy.* When $D(f) = emptyset$, $f$ is nilpotent and $R_f = {0}$; otherwise replacing $R$ by
$R_f$ reduces to $f = 1$, where @ag-c7-lem-principal-cover gives a finite subcover with
$1 = sum_k c_k h_k^P$ for high powers $h_k^P$. We clear finitely many denominators on the finite subcover,
assemble $s = sum_k c_k b_k$, and extend agreement to all $i in I$ via locality.

#proof[
  If $D(f) = emptyset$, then $f$ lies in every prime of $R$, hence is nilpotent by @ag-c1-thm-prime-intersection, so $R_f = {0}$ and both claims are
  trivial. Assume $D(f) != emptyset$ and set $A = R_f$ and $overline(g)_i = g_i/1 in A$. By @ag-c2-thm-prime-correspondence,
  $upright("Spec")(A)$ identifies with $D(f)$ and $D_A (overline(g)_i)$ with $D(g_i)$. Since
  $D(g_i) subset.eq D(f)$, $f$ is invertible in $R_(g_i)$, so @ag-c2-thm-localization-universal identifies
  $A_(overline(g)_i) tilde.equiv R_(g_i)$ and $A_(overline(g)_i overline(g)_j) tilde.equiv R_(g_i g_j)$
  compatibly with restriction. Replacing $R$ by $A$ and $g_i$ by $overline(g)_i$, we may assume $f = 1$ and
  $upright("Spec")(R) = union.big_(i in I) D(g_i)$ with $R != {0}$.

  By @ag-c7-lem-principal-cover, pick $h_1, dots, h_r$ among the $g_i$ ($h_k = g_(i_k)$, $r >= 1$) such that $1 in (h_1, dots, h_r)$. For every $P
  >= 1$, raising $1 = sum_(k=1)^r d_k h_k$ to the power $r P$ produces terms containing $h_1^(e_1) dots h_r^(e_r)$ with $e_1 + dots + e_r = r P$, so
  at least one
  $e_k >= P$ in each term; thus $1 = sum_(k=1)^r c_k h_k^P$ for some $c_k in R$.

  *Locality.* If $s in R$ maps to $0$ in every $R_(g_i)$, then $h_k^(n_k) s = 0$ in $R$ for some
  $n_k >= 1$ ($1 <= k <= r$). Taking $P = max(n_1, dots, n_r)$ and $1 = sum_(k=1)^r c_k h_k^P$ gives
  $s = sum_(k=1)^r c_k (h_k^P s) = 0$.

  *Gluing.* Given a compatible family $(s_i)_(i in I)$, write $s_(i_k) = a_k / h_k^(n_k)$ in $R_(h_k)$ with $n_k >= 1$. Setting $N = max(n_1, dots,
  n_r)$ and replacing $a_k$ by $a_k h_k^(N - n_k)$ writes
  $s_(i_k) = a_k / h_k^N$ for all $k$. Unlike @ag-c7-ex-spec-z-sheaf, $R$ need not lie in a common fraction field, so compatibility in $R_(h_k h_l)$ gives $m_(k l) >= 1$ with
  $(h_k h_l)^(m_(k l)) (h_l^N a_k - h_k^N a_l) = 0$ in $R$. Let $M = max_(1 <= k, l <= r) m_(k l)$,
  $P = M + N$, and $b_k = h_k^M a_k$; then $s_(i_k) = b_k / h_k^P$ and $h_l^P b_k = h_k^P b_l$ in $R$ for
  all $1 <= k, l <= r$.

  Choose $c_1, dots, c_r in R$ with $1 = sum_(k=1)^r c_k h_k^P$ and set $s = sum_(k=1)^r c_k b_k in R$. For each $l = 1, dots, r$,
  $
    h_l^P s = sum_(k=1)^r c_k (h_l^P b_k) = sum_(k=1)^r c_k (h_k^P b_l) = (sum_(k=1)^r c_k h_k^P) b_l = b_l,
  $
  so $s/1 = b_l / h_l^P = s_(i_l)$ in $R_(h_l)$. For any $i in I$, $D(g_i)$ is covered by the finite family
  $D(g_i h_1), dots, D(g_i h_r)$; on each $D(g_i h_k)$, the restriction of $s$ matches $s_(i_k)$, which
  matches $s_i$ by compatibility. Applying locality to $R_(g_i)$ on this cover forces $s/1 = s_i$ in
  $R_(g_i)$.
]

Because the principal opens form a basis closed under finite intersections, @ag-c7-prop-structure-sheaf extends uniquely to a sheaf on all open
subsets of $upright("Spec")(R)$.

#definition("Structure sheaf on an affine spectrum")[
  Let $R$ be a commutative unital ring. The *structure sheaf* $cal(O)_(upright("Spec")(R))$ is the unique sheaf of rings on
  $upright("Spec")(R)$ whose sections on each principal open $D(f)$ are $R_f$, with restrictions given by the canonical
  localization maps. In particular,
  $ Gamma(upright("Spec")(R), cal(O)_(upright("Spec")(R))) = R_1 = R. $
] <ag-c7-def-structure-sheaf>

To keep proof status transparent: @ag-c7-prop-structure-sheaf proves the sheaf axiom on the basis $D(f)$ in full, while the topological extension to
arbitrary open sets $U subset.eq upright("Spec")(R)$ (whose sections are compatible families
$(s_f)_(D(f) subset.eq U)$) is cited in the reference note below.

#example("The spectrum of a field")[
  If $K$ is a field, $upright("Spec")(K)$ has one point, $(0)$, and its only nonempty open set is $D(1)$. Its structure sheaf has global sections
  and unique stalk equal to $K$, distinguishing
  $upright("Spec")(K)$ from $upright("Spec")(L)$ for non-isomorphic fields $L$ and from
  $upright("Spec")(k[epsilon] slash (epsilon^2))$ in @ag-c7-ex-nilpotent despite identical point sets.
] <ag-c7-ex-field-spectrum>

== Locally Ringed Spaces, Schemes, and the Affine Correspondence <ag-c7-sec-affine>

To compare spectra geometrically, we compute their stalks and isolate the morphisms that preserve local behavior.

#recall("Local rings and localization at a prime")[
  By @ag-c2-def-local-ring, a *local ring* $(R, m)$ is a nonzero commutative unital ring with a unique maximal ideal $m$ (equivalently, the
  non-units form the ideal $m$), and residue field $R slash m$. By @ag-c2-thm-prime-local, for any prime
  $p$ of $R$, $R_p = (R without p)^(-1) R$ is local with maximal ideal $p R_p$ and residue field $kappa(p) = R_p slash (p R_p)
  tilde.equiv upright("Frac")(R slash p)$.
]

A unital homomorphism $phi : A -> B$ between local rings $(A, m_A)$ and $(B, m_B)$ is *local* if
$phi(m_A) subset.eq m_B$. Equivalently, $phi^(-1)(m_B) = m_A$: if $phi(m_A) subset.eq m_B$, then
$phi^(-1)(m_B)$ is a proper ideal (as $phi(1) = 1 in.not m_B$) containing $m_A$, hence equals $m_A$ by
maximality.

#definition("Locally ringed space")[
  A *ringed space* is a topological space $X$ equipped with a sheaf of commutative unital rings $cal(O)_X$. A *morphism of ringed spaces* $(f,
  f^hash) : (X, cal(O)_X) -> (Y, cal(O)_Y)$ consists of a continuous map $f : X -> Y$ together with unital ring homomorphisms $f^hash_V : cal(O)_Y
  (V) -> cal(O)_X (f^(-1)(V))$ for every open $V subset.eq Y$, compatible with restrictions ($rho^X_(f^(-1)(V), f^(-1)(W)) compose f^hash_V =
  f^hash_W compose rho^Y_(V, W)$ for $W subset.eq V$). By @ag-c7-lem-direct-limit, each $p in X$ acquires an induced stalk homomorphism
  $ f^hash_p : cal(O)_(Y, f(p)) -> cal(O)_(X, p), quad [(V, s)] |-> [(f^(-1)(V), f^hash_V (s))]. $

  A ringed space is *locally ringed* if every stalk $cal(O)_(X, p)$ is a local ring (with maximal ideal
  $m_(X, p)$), and a *morphism of locally ringed spaces* is a morphism of ringed spaces whose stalk maps are
  local:
  $
    forall p in X, quad cal(O)_(X, p) "local", \
    forall p in X, quad (f^hash_p)^(-1)(m_(X, p)) = m_(Y, f(p)).
  $
] <ag-c7-def-lrs>

Geometrically, elements of $m_(X, p)$ are germs of functions *vanishing at $p$* (non-units near $p$), so
$(f^hash_p)^(-1)(m_(X, p)) = m_(Y, f(p))$ says that a function vanishes at $f(p)$ if and only if its
pullback vanishes at $p$. Dropping this condition lets algebraic maps ignore where points land.

#example("A ringed-space map that fails to be local")[
  Fix a prime integer $p$, set $X = upright("Spec")(QQ)$ (one point $(0)$, stalk $QQ$, maximal ideal $(0)$), and set $Y =
  upright("Spec")(ZZ_((p)))$, which has generic point $(0)$ and closed point $m = p ZZ_((p))$. The open sets of $Y$ are
  $emptyset$, $D(p) = {(0)}$, and $Y$. Define $f : X -> Y$ by $f((0)) = m$, let
  $f^hash_Y : ZZ_((p)) -> QQ$ be the inclusion, and let $f^hash_(D(p)) : QQ -> {0}$ and
  $f^hash_emptyset : {0} -> {0}$ be the zero-ring maps (since $f^(-1)(D(p)) = emptyset$). This commutes
  with restrictions, giving a morphism of ringed spaces. Yet the stalk map
  $f^hash_((0)) : ZZ_((p)) arrow.hook QQ$ sends $p in m$ to a unit in $QQ$, so
  $(f^hash_((0)))^(-1)((0)) = (0) != m$: $(f, f^hash)$ is *not* a morphism of locally ringed spaces.
] <ag-c7-ex-nonlocal-morphism>

We now identify every stalk of $upright("Spec")(R)$ with the local ring $R_p$.

#theorem("Stalks of the structure sheaf")[
  Let $R$ be a commutative unital ring, $p in upright("Spec")(R)$, and $cal(O)_(upright("Spec")(R))$ its structure sheaf. Then
  $ cal(O)_(upright("Spec")(R), p) tilde.equiv R_p. $
  This is a local ring with unique maximal ideal $p R_p$ and residue field
  $ kappa(p) = R_p slash (p R_p) tilde.equiv upright("Frac")(R slash p). $
] <ag-c7-thm-stalk>

*Proof strategy.* Because the principal opens $D(s)$ with $s in.not p$ form a neighborhood basis at $p$, we map $a/s in R_p$ to the germ of $a/s in
R_s$ on $D(s)$ and verify well-definedness, surjectivity, and injectivity on basic neighborhoods.

#proof[
  Since $p in D(s)$ iff $s in.not p$, every $a/s in R_p$ defines a section $a/s in R_s$ on $D(s)$ and hence a germ $Phi(a/s) = [(D(s), a/s)] in
  cal(O)_(upright("Spec")(R), p)$. If $a/s = a'/s'$ in $R_p$, some $u in R without p$ satisfies $u(s' a - s a') = 0$, so $a/s$ and $a'/s'$ already
  agree in
  $R_(s s' u)$ over $D(s s' u) subset.eq D(s) inter D(s')$; thus $Phi$ is well-defined. Adding and
  multiplying on $D(s t) = D(s) inter D(t)$ shows $Phi$ is a unital ring homomorphism.

  For surjectivity, represent a germ at $p$ by a section on an open neighborhood $U$ of $p$, pick a basic neighborhood $D(f) subset.eq U$ with $f
  in.not p$, and restrict to get $a/f^n in R_f$, which equals
  $Phi(a/f^n)$. For injectivity, if $Phi(a/s) = 0$, then $a/s$ vanishes on some basic neighborhood
  $D(g) subset.eq D(s)$ with $g in.not p$; replacing $g$ by $g s$ ensures $a/s = 0$ in $R_(g s)$, so
  $(g s)^N a = 0$ in $R$ for some $N >= 1$. Since $g s in R without p$, we get $a/s = 0$ in $R_p$. The
  local-ring and residue-field claims follow from @ag-c2-thm-prime-local.
]

Hence $(upright("Spec")(R), cal(O)_(upright("Spec")(R)))$ is a locally ringed space for every commutative unital ring $R$ (vacuously when $R = {0}$,
where $upright("Spec")({0}) = emptyset$). Just as smooth manifolds patch together open subsets of $RR^n$, schemes patch together affine
spectra. For an open subset $U subset.eq X$ of a ringed space $(X, cal(O)_X)$, restricting $cal(O)_X$ to open subsets
$V subset.eq U$ defines the *restricted sheaf* $cal(O)_X|_U$.

#definition("Scheme")[
  An *affine scheme* is a locally ringed space isomorphic (as a locally ringed space) to
  $(upright("Spec")(R), cal(O)_(upright("Spec")(R)))$ for some commutative unital ring $R$. A *scheme* is a
  locally ringed space $(X, cal(O)_X)$ admitting an affine open cover:
  $
    exists (U_i)_(i in I) "open cover of" X, forall i in I, exists R_i, \
    quad (U_i, cal(O)_X|_(U_i)) tilde.eq (upright("Spec")(R_i), cal(O)_(upright("Spec")(R_i))).
  $
  Each such $U_i$ is an *affine open subscheme*, and a *morphism of schemes* is a morphism of locally ringed
  spaces.
] <ag-c7-def-scheme>

@ag-c7-thm-stalk and the local-homomorphism axiom (@ag-c7-def-lrs) together ensure that scheme morphisms between affine schemes recover precisely
unital ring homomorphisms in reverse.

#theorem("The affine correspondence")[
  The assignment $R |-> upright("Spec")(R)$ is contravariant on commutative unital rings and unital ring homomorphisms. It induces a contravariant
  equivalence between the category of affine schemes and the category of commutative unital rings. In particular, for such rings $R, S$, morphisms
  $upright("Spec")(S) -> upright("Spec")(R)$ correspond bijectively to unital ring homomorphisms $R -> S$.
] <ag-c7-thm-affine-correspondence>

*Proof strategy.* A ring map $u : R -> S$ pulls primes back via $f(q) = u^(-1)(q)$ and localizes to
$R_g -> S_(u(g))$ on basic opens, defining a locally ringed space morphism with global-sections map $u$.
Conversely, for any scheme morphism $(f, f^hash)$ with global-sections map $u$, locality on stalks forces
$f(q) = u^(-1)(q)$, and the universal property of localization fixes $f^hash$ on every basic open $D(g)$
and hence on the entire sheaf.

#proof[
  *From $u : R -> S$ to $(f, f^hash)$.* For $q in upright("Spec")(S)$, $f(q) = u^(-1)(q)$ is prime in $R$, and for every $g in R$, $f^(-1)(D(g)) =
  D(u(g))$ is open, so $f$ is continuous. By @ag-c2-thm-localization-universal, the composite $R ->^u S -> S_(u(g))$ induces a unique unital
  homomorphism $u_g : R_g -> S_(u(g))$, $a/g^n |-> u(a)/u(g)^n$. Whenever $D(h) subset.eq D(g)$, uniqueness in @ag-c2-thm-localization-universal
  makes the $u_g$ commute with basic restrictions, so the basis-sheaf extension principle produces unique sheaf homomorphisms
  $f^hash_V : cal(O)_(upright("Spec")(R))(V) -> cal(O)_(upright("Spec")(S))(f^(-1)(V))$ with
  $f^hash_(upright("Spec")(R)) = u_1 = u$. Under @ag-c7-thm-stalk, $f^hash_q : R_p -> S_q$ ($p = u^(-1)(q)$)
  sends $a/s |-> u(a)/u(s)$, mapping $p R_p$ into $q S_q$; thus $(f, f^hash)$ is a scheme morphism.

  *Recovery from $(f, f^hash)$.* Conversely, let $(f, f^hash) : upright("Spec")(S) -> upright("Spec")(R)$ be a morphism of schemes and set $u =
  f^hash_(upright("Spec")(R)) : R -> S$. Fix $q in upright("Spec")(S)$ and write $p = f(q)$. Restricting global sections to stalks gives $f^hash_q
  (a/1) = u(a)/1$ for all
  $a in R$. Because $f^hash_q$ is local, $(f^hash_q)^(-1)(q S_q) = p R_p$; using
  @ag-c2-thm-prime-correspondence to contract $p R_p$ and $q S_q$ yields, for every $a in R$,
  $
    a in p <==> a/1 in p R_p <==> u(a)/1 = f^hash_q (a/1) in q S_q <==> u(a) in q <==> a in u^(-1)(q),
  $
  forcing $f(q) = u^(-1)(q)$ and $f^(-1)(D(g)) = D(u(g))$. Restricting to $D(g)$ gives
  $rho^S_(upright("Spec")(S), D(u(g))) compose u = f^hash_(D(g)) compose rho^R_(upright("Spec")(R), D(g))$,
  so uniqueness in @ag-c2-thm-localization-universal forces $f^hash_(D(g)) = u_g$. Covering any open
  $V subset.eq upright("Spec")(R)$ by basic opens $D(g) subset.eq V$ and applying sheaf locality on
  $f^(-1)(V)$ determines $f^hash_V$ uniquely.

  *Equivalence.* The constructions $u |-> (f, f^hash)$ and $(f, f^hash) |-> f^hash_(upright("Spec")(R))$ are mutually inverse, reverse composition,
  and preserve identities. Since every affine scheme is isomorphic to some $upright("Spec")(R)$, this gives a contravariant equivalence.
]

== Gluing Schemes <ag-c7-sec-gluing>

Just as smooth curves and surfaces are assembled by gluing flat charts along overlaps, non-affine schemes are constructed by gluing
affine pieces along open subschemes. The identity and inverse conditions make chart identification reflexive and symmetric, while the triple-overlap
*cocycle condition* prevents contradictions when identifying points across three charts.

#theorem("Gluing theorem for schemes")[
  Let $(X_i, cal(O)_i)$ be schemes indexed by $i$. For each pair $i, j$, suppose given open subschemes
  $U_(i j) subset.eq X_i$ and isomorphisms $phi_(i j) : U_(i j) -> U_(j i)$, with $U_(i i) = X_i$,
  $phi_(i i) = upright("id")$, and $phi_(j i) = phi_(i j)^(-1)$. Assume the *cocycle condition*: for every
  triple $i, j, k$, the restriction of $phi_(i j)$ maps $U_(i j) inter U_(i k)$ isomorphically onto
  $U_(j i) inter U_(j k)$, and
  $ phi_(j k) compose phi_(i j) = phi_(i k) $
  as scheme morphisms on $U_(i j) inter U_(i k)$.

  Then the pieces can be identified along the $phi_(i j)$ to form a scheme $X$, covered by open subschemes isomorphic to the
  $X_i$, with structure sheaves gluing compatibly. The result is unique up to a unique isomorphism respecting the given
  inclusions $X_i -> X$.
] <ag-c7-thm-gluing>

#proof-sketch[
  Form the quotient space $X = (union.sq.big_i X_i) slash (~)$ identifying $x in U_(i j)$ with
  $phi_(i j)(x) in U_(j i)$. The identity, inverse, and cocycle conditions make $~$ an equivalence relation
  under which each $psi_i : X_i -> X$ embeds openly with $psi_i (U_(i j)) = psi_i (X_i) inter psi_j (X_j)$. Define $cal(O)_X (W)$ to consist of
  families $(s_i)_i$ with $s_i in cal(O)_i (psi_i^(-1)(W))$ matching via $phi_(i j)^hash$ on $U_(i j)$. Because every point lies in some affine open
  inside an $X_i$,
  $(X, cal(O)_X)$ is a scheme. Verifying the full quotient-topology openness, sheaf-gluing details, and
  universal uniqueness is omitted; see Stacks Project, *Schemes*, Ch. 26, #("\u{00A7}")#("\u{00A7}")5--6, 9, 14, and Vakil, *The Rising Sea* (21 Oct 2025), #("\u{00A7}")#("\u{00A7}")2.2--2.5, 4.4.
]

When gluing just *two* schemes $X_0$ and $X_1$, every triple $(i, j, k) in {0, 1}^3$ repeats at least two indices, so the cocycle condition reduces
automatically to $phi_(1 0) = phi_(0 1)^(-1)$.

#example("The projective line by two affine charts")[
  Let $k$ be a field and set $X_0 = upright("Spec")(k[t])$ and $X_1 = upright("Spec")(k[s])$. Their principal opens $U_(0 1) = D(t) subset.eq X_0$
  and $U_(1 0) = D(s) subset.eq X_1$ are the affine schemes
  $upright("Spec")(k[t, t^(-1)])$ and $upright("Spec")(k[s, s^(-1)])$. By
  @ag-c7-thm-affine-correspondence, the $k$-algebra isomorphism
  $ phi^hash : k[s, s^(-1)] -> k[t, t^(-1)], quad s |-> t^(-1), quad s^(-1) |-> t $
  induces a scheme isomorphism $phi_(0 1) : D(t) -> D(s)$ with inverse $phi_(1 0)$ ($t |-> s^(-1)$). Because there are only two charts,
  @ag-c7-thm-gluing applies immediately and produces the *projective line* $P^1_k$.

  For any $a in k^times$, the closed point $(t - a) in D(t)$ maps under $phi_(0 1)$ to
  $(phi^hash)^(-1)((t - a)) = (s - a^(-1)) in D(s)$, matching classical projective ratios
  $[1 : a] = [a^(-1) : 1]$. The origins $(t) in X_0$ and $(s) in X_1$ lie outside the overlap and represent
  $[1 : 0]$ and $[0 : 1]$, while the generic points $(0)$ glue together. A global section in
  $Gamma(P^1_k, cal(O)_(P^1_k))$ restricts to polynomials $f(t) in k[t]$ and $g(s) in k[s]$ satisfying
  $f(t) = g(t^(-1))$ in $k[t, t^(-1)]$, forcing both to be constants in $k$; hence $P^1_k$ is not affine
  (an affine scheme with global sections $k$ would have only one point).
] <ag-c7-ex-projective-line>

Changing the transition map on the exact same charts $D(t)$ and $D(s)$ from $s = 1/t$ to $s = t$ yields a completely different scheme---the affine
line with a doubled origin (@ag-c7-ex-gluing).

== Nilpotents and Generic Points as Geometric Data <ag-c7-sec-nilpotents>

We can now see concretely how schemes retain the infinitesimal structure discarded by radical ideals in Chapter 6.

#example("A one-point scheme with a nontrivial local ring")[
  Let $R = k[epsilon] slash (epsilon^2)$. Every prime ideal contains the nilpotent $epsilon$, and
  $R slash (epsilon) tilde.equiv k$, so $upright("Spec")(R)$ has a single point $p = (epsilon)$---the same
  underlying topological space as $upright("Spec")(k)$. Yet $R$ is already local, so by @ag-c7-thm-stalk its stalk is $R_p = R != k$, and by
  @ag-c7-thm-affine-correspondence the two schemes are not isomorphic.

  Informal first-order Taylor expansion explains the geometry: for any polynomial $f(t) in k[t]$ with formal algebraic derivative $f'(t)$,
  expanding in $k[epsilon] slash (epsilon^2)$ gives
  $ f(a + b epsilon) = f(a) + f'(a) b epsilon quad (epsilon^2 = 0). $
  By @ag-c7-thm-affine-correspondence, $k$-algebra maps $u : k[t] -> k[epsilon] slash (epsilon^2)$ correspond to scheme morphisms
  $upright("Spec")(k[epsilon] slash (epsilon^2)) -> upright("Spec")(k[t])$ over $upright("Spec")(k)$. Choosing $u(t)
  = a + b epsilon$ specifies a point $a in k$ together with a *tangent vector* $b in k$ at $a$; more generally, a $k$-morphism
  into
  $upright("Spec")(k[x_1, dots, x_n] slash (f))$ sends $x_i |-> a_i + b_i epsilon$ satisfying $f(a) = 0$
  and $sum_(i=1)^n frac(partial f, partial x_i)(a) b_i = 0$.
] <ag-c7-ex-nilpotent>

#remark("Points versus scheme structure")[
  Schemes extend classical point-set geometry in two independent directions. First, any prime ideal
  $p in upright("Spec")(R)$ is a topological point even when $kappa(p) = upright("Frac")(R slash p)$ is larger
  than the base field; for instance, $(0)$ in $upright("Spec")(k[t])$ or $upright("Spec")(ZZ)$ is a *generic point* whose closure $V((0))$ is the
  entire space and whose stalk is $k(t)$ or $QQ$. Second, nilpotents in $R$ enrich the structure sheaf and stalks without changing the point set,
  recording infinitesimal tangency and multiplicity.
] <ag-c7-rem-points>

Returning to the opening question from Chapter 6, equipping $upright("Spec")(R)$ with its structure sheaf resolves both classical Nullstellensatz
limitations simultaneously: nilpotent algebra survives inside the stalks $R_p$, and arbitrary commutative unital rings---from non-closed fields to
$ZZ$---become geometric spaces whose morphisms correspond contravariantly to ring maps.

#key-idea[
  A *scheme* is a locally ringed space covered by affine open patches
  $(upright("Spec")(R), cal(O)_(upright("Spec")(R)))$, where sections on basic opens $D(f)$ are
  localizations $R_f$ and the stalk at a prime $p$ is the local ring $R_p$. Requiring morphisms of schemes to act locally on stalks makes geometric
  maps between affine schemes correspond bijectively to unital ring homomorphisms; gluing extends this local algebra to global spaces such as
  $P^1_k$.
]

In @ag-unit-projective, we study projective spaces $P^n (k)$ and projective algebraic sets via homogeneous coordinates, linking the two-chart scheme
$P^1_k$ (@ag-c7-ex-projective-line) directly to its standard homogeneous affine charts.

#reference-note[
  For sheaves, stalks, sheafification, and ringed spaces, see Stacks Project, *Sheaves on Spaces*, Ch. 6, #("\u{00A7}")#("\u{00A7}")7, 11, 17, 25 (version `ed88ff78`,
  compiled 14 July 2026); the local reference is `textbook/part10/Stacks-Project-Ch06-Sheaves-on-Spaces.pdf`. Affine schemes and their
  gluing are treated in Stacks Project, *Schemes*, Ch. 26, #("\u{00A7}")#("\u{00A7}")2, 5--6, 9, 14, and Vakil, *The Rising Sea*, official author notes, 21 October 2025,
  #("\u{00A7}")#("\u{00A7}")2.2--2.5, 4.1--4.4. The basis-to-all-opens sheaf extension is cited from these references, and the general gluing theorem is given as an
  explicitly marked proof sketch.
]

== Exercises <ag-c7-sec-exercises>

#exercise("(foundational) Check the sheaf axiom on a two-set cover")[
  Let $X=U union V$, where $U$ and $V$ are open subsets of a topological space $X$, and let $cal(O)$ be a sheaf
  of rings on $X$. Prove that the set of pairs $(s_U,s_V)$ with $s_U in cal(O)(U)$, $s_V in cal(O)(V)$, and
  equal restrictions to $U inter V$ is naturally isomorphic as a ring to $cal(O)(X)$.
] <ag-c7-ex-foundational>

#exercise("\u{25C6} Compute a stalk on the affine line")[
  For $R=k[t]$ and the prime ideal $p=(t)$, identify $R_p$, its maximal ideal, and its residue field. Describe which fractions represent units in
  $R_p$.
] <ag-c7-ex-stalk>

#exercise("Basic opens and restrictions")[
  Prove $D(f) inter D(g)=D(f g)$ and that the restriction from $R_f$ to $R_(f g)$ is the canonical localization map. For
  $R=k[t]$, determine the sections on $D(1)$ and on $D(0)$.
] <ag-c7-ex-basic-opens>

#exercise("\u{25C6} A different gluing parameter")[
  Glue $upright("Spec")(k[t])$ to $upright("Spec")(k[s])$ along $D(t)$ and $D(s)$ using $s=t$ instead of
  $s=1/t$. Identify the resulting scheme and justify the identification by its two charts and transition
  map.
] <ag-c7-ex-gluing>

#exercise("Nilpotents and prime ideals")[
  For $R=k[epsilon] slash (epsilon^3)$, determine $upright("Spec")(R)$, its unique local ring, and its residue field. Compare it with
  $upright("Spec")(k)$ as a topological space and as a locally ringed space.
] <ag-c7-ex-nilpotents>

#exercise("Direct limits and the rationals")[
  + Suppose $(R_i, phi_(i j))$ is a directed system of rings over a directed poset $(I, <=)$ with a greatest element $m$ (so
    $i <= m$ for all $i in I$). Prove that $dirlim_(i in I) R_i tilde.equiv R_m$.
  + For integers $n >= 1$, set $R_n = ZZ[1/n!]$ with inclusions $R_n arrow.hook R_(n')$ for $n <= n'$. Use @ag-c7-lem-direct-limit to prove
    $dirlim_(n >= 1) ZZ[1/n!] tilde.equiv QQ$.
] <ag-c7-ex-direct-limit>

#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/template.typ": pdf-math-align, pdf-math-break
#import "/notes/common/tables.typ": data-table

= Riemann Surfaces, Uniformization, and Algebraic Curves <p7-note-riemann-surfaces>

Core Chapters 1--3 develop holomorphic functions, residues, and conformal mapping on open subsets of the complex plane (@cha-c01, @cha-c02, @cha-c03). Yet multi-valued expressions such as $sqrt(z)$, $log z$, and solutions of algebraic equations $P(z, w) = 0$ immediately force analysis off a single planar domain onto a global one-dimensional complex manifold---a *Riemann surface*. This perspective turns complex analysis into a junction connecting four Parts of this book: covering spaces and fundamental groups (#part-ref(<co4-unit-topology>, [Part V Chapter 3])), constant-curvature surfaces and hyperbolic geometry (#part-ref(<dg-ch05>, [Part IX Chapter 5])), projective algebraic curves (#part-ref(<ag-unit-projective>, [Part X Chapter 8])), and conformal mapping in the plane (@cha-c03).

== Complex Atlases, Holomorphic Maps, and Local Ramification <p7-rs-sec-atlas>

#definition("Riemann surface and holomorphic map")[
  A *Riemann surface* is a connected Hausdorff second-countable topological space $X$ equipped with a maximal *holomorphic atlas* $cal(A) = {(U_alpha, phi_alpha)}$, where each chart $phi_alpha : U_alpha -> V_alpha subset.eq CC$ is a homeomorphism onto an open subset of $CC$ and every transition map
  $
    phi_beta compose phi_alpha^(-1) : phi_alpha (U_alpha inter U_beta) -> phi_beta (U_alpha inter U_beta)
  $
  is holomorphic.
  A continuous map $f : X -> Y$ between Riemann surfaces is *holomorphic* if $psi compose f compose phi^(-1)$ is holomorphic in the sense of @cha-c01 for every chart $phi$ on $X$ and chart $psi$ on $Y$. A *meromorphic function* on $X$ is a holomorphic map $f : X -> hat(CC) = PP^1 (CC)$ not identically equal to $infinity$.
] <p7-rs-def-surface>

#example("Three canonical prototypes")[
  + *The Riemann sphere* $hat(CC) = CC union {infinity} tilde.eq PP^1 (CC)$, covered by $U_0 = CC$ with $z |-> z$ and $U_infinity = (CC without {0}) union {infinity}$ with $z |-> 1 slash z$ (and $infinity |-> 0$). Transition $w = 1 slash z$ is holomorphic on $CC^*$.
  + *Complex tori* $CC slash Lambda$, where $Lambda = ZZ omega_1 + ZZ omega_2$ is a rank-$2$ lattice with $op("Im")(omega_2 slash omega_1) > 0$. Because translations are holomorphic, the quotient inherits a unique Riemann surface structure of genus $g = 1$.
  + *The upper half-plane* $HH = {z in CC : op("Im")(z) > 0}$ and its quotients $Gamma backslash HH$ by torsion-free discrete subgroups $Gamma subset.eq op("PSL")_2 (RR)$ acting by M#("\u{00F6}")bius transformations $z |-> (a z + b) slash (c z + d)$.
] <p7-rs-ex-prototypes>

#theorem("Local normal form, open mapping, and degree")[
  Let $f : X -> Y$ be a nonconstant holomorphic map between Riemann surfaces.
  + *(Local ramification)* For every $p in X$, there exist centered local charts $phi$ around $p$ ($phi(p) = 0$) and $psi$ around $f(p)$ ($psi(f(p)) = 0$) and a unique integer $e_p (f) >= 1$, the *ramification index* of $f$ at $p$, such that
    $
      (psi compose f compose phi^(-1))(z) = z^(e_p (f)).
    $
    Consequently, $f$ is an open map, its fibers are discrete, and $f$ is a local biholomorphism at $p$ iff $e_p (f) = 1$.
  + *(Global degree on compact surfaces)* If $X$ is compact, then $Y$ is also compact, $f$ is surjective, and there exists a positive integer $deg(f) >= 1$ such that for every $q in Y$,
    $
      sum_(p in f^(-1)(q)) e_p (f) = deg(f).
    $
] <p7-rs-thm-local-degree>

#proof[
  In centered charts around $p$ and $f(p)$, the nonconstant holomorphic function $g = psi compose f compose phi^(-1)$ satisfies $g(0) = 0$ and has a finite vanishing order $e >= 1$, so $g(z) = z^e h(z)$ with $h(0) != 0$. On a small disk around $0$, $h$ admits a holomorphic $e$-th root $r(z)$ with $r(0) != 0$. Setting $tilde(phi)(z) = z r(z)$ defines a biholomorphic coordinate change near $0$ (since $tilde(phi)'(0) = r(0) != 0$) in which $f$ takes the form $w |-> w^e$. Since $w |-> w^e$ is open with discrete fibers, $f$ is open and $f(X)$ is open in $Y$.
  When $X$ is compact, $f(X)$ is also compact, hence closed in Hausdorff $Y$; connectedness of $Y$ forces $f(X) = Y$, so $Y$ is compact. The fiber $f^(-1)(q)$ is discrete in compact $X$, hence finite. Around each $p_i in f^(-1)(q)$, the normal form $z |-> z^(e_i)$ shows that every point $q'$ sufficiently close to $q$ has exactly $e_i$ preimages counted with multiplicity inside a small chart neighborhood of $p_i$. Because $X without union.big_i U_i$ is compact and avoids $q$, its image avoids a neighborhood of $q$, so the function $q |-> sum_(p in f^(-1)(q)) e_p (f)$ is locally constant on connected $Y$, hence constant.
] <p7-rs-proof-local-degree>

#corollary("No nonconstant holomorphic functions on compact Riemann surfaces")[
  Every holomorphic function $f : X -> CC$ on a compact Riemann surface $X$ is constant. Every nonconstant meromorphic function $f : X -> hat(CC)$ has the same number of zeros and poles counted with multiplicity: $sum_(p in X) op("ord")_p (f) = 0$.
] <p7-rs-cor-compact-holomorphic>

#proof[
  If $f : X -> CC$ were nonconstant, @p7-rs-thm-local-degree would make $f(X)$ both open and compact in $CC$, contradicting connectedness of $CC$. For a nonconstant meromorphic map $f : X -> hat(CC)$, the number of zeros counted with multiplicity is $sum_(p in f^(-1)(0)) e_p (f) = deg(f)$, which equals the number of poles $sum_(p in f^(-1)(infinity)) e_p (f) = deg(f)$.
] <p7-rs-proof-compact-holomorphic>

== The Riemann--Hurwitz Formula and Divisors <p7-rs-sec-hurwitz-rr>

A compact Riemann surface $X$ is orientable (holomorphic transition maps have positive real Jacobian $|phi'(z)|^2 > 0$), so topologically it is a closed orientable surface of a unique genus $g(X) in NN$ with Euler characteristic $chi(X) = 2 - 2 g(X)$. Ramified holomorphic coverings relate the genera of $X$ and $Y$ quantitatively.

#theorem("Riemann\u{2013}Hurwitz formula")[
  Let $f : X -> Y$ be a nonconstant holomorphic map of degree $d = deg(f)$ between compact Riemann surfaces of genera $g(X)$ and $g(Y)$. Then
  $
    2 g(X) - 2 = d (2 g(Y) - 2) + sum_(p in X) (e_p (f) - 1).
  $
  In particular, the total ramification $R(f) := sum_(p in X) (e_p (f) - 1)$ is always an even nonnegative integer, and $g(X) >= g(Y)$ whenever $g(Y) >= 1$ or $R(f) > 0$.
] <p7-rs-thm-riemann-hurwitz>

#proof[
  Choose a finite triangulation of $Y$ with $V$ vertices, $E$ edges, and $F$ faces such that every branch value $f(p)$ (where $e_p (f) > 1$) is among the vertices. Because $f$ is an unramified $d$-sheeted covering over the complement of the branch values, pulling back the triangulation yields a triangulation of $X$ with $d F$ faces and $d E$ edges. Over each vertex $q in Y$, the number of preimages is $|f^(-1)(q)| = d - sum_(p in f^(-1)(q)) (e_p (f) - 1)$. Summing over all $V$ vertices gives $V_X = d V - sum_(p in X) (e_p (f) - 1)$. Computing Euler characteristics:
  $
    2 - 2 g(X) #pdf-math-align = chi(X) = V_X - d E + d F #pdf-math-break
    #pdf-math-align = d (V - E + F) - sum_(p in X) (e_p (f) - 1) #pdf-math-break
    #pdf-math-align = d (2 - 2 g(Y)) - R(f).
  $
  Negating both sides yields the Riemann--Hurwitz formula.
] <p7-rs-proof-riemann-hurwitz>

#example("Hyperelliptic curves")[
  Consider the smooth compactification $X$ of the affine curve $w^2 = product_(j=1)^(2 g + 2) (z - a_j)$ with distinct roots $a_j in CC$. Projection $(z, w) |-> z$ defines a degree-$2$ holomorphic map $X -> hat(CC)$ unramified at $infinity$ and ramified with $e_p = 2$ at the $2 g + 2$ points $(a_j, 0)$. Since $g(hat(CC)) = 0$, @p7-rs-thm-riemann-hurwitz gives $2 g(X) - 2 = 2 (-2) + (2 g + 2)(2 - 1) = 2 g - 2$, confirming $g(X) = g$. When $g = 1$ (four branch points, or three finite plus $infinity$), $X$ is an elliptic curve (#note-ref(<p10-note-elliptic-curves>, [Part X Extended Note 4])).
] <p7-rs-ex-hyperelliptic>

#definition("Divisors, canonical class, and Riemann\u{2013}Roch spaces")[
  On a compact Riemann surface $X$, the *divisor group* $op("Div")(X) := plus.o.big_(p in X) ZZ dot p$ consists of finite formal integer combinations $D = sum_p n_p p$, with *degree* $deg(D) := sum_p n_p$ and partial order $D >= 0$ iff $n_p >= 0$ for all $p$.
  + Every nonzero meromorphic function $f in cal(M)(X)^*$ defines a *principal divisor* $op("div")(f) := sum_p op("ord")_p (f) dot p$, which satisfies $deg(op("div")(f)) = 0$ by @p7-rs-cor-compact-holomorphic. The principal divisors form the subgroup $op("Prin")(X) := {op("div")(f) : f in cal(M)(X)^*}$.
  + Every nonzero meromorphic $1$-form $omega$ (written locally as $h(z) dif z$) defines a *canonical divisor* $K = op("div")(omega) := sum_p op("ord")_p (h) dot p$, whose linear equivalence class $[K] in op("Pic")(X) := op("Div")(X) slash op("Prin")(X)$ is independent of $omega$. Indeed, the ratio of two nonzero meromorphic $1$-forms is a nonzero meromorphic function.
  + For $D in op("Div")(X)$, the *Riemann--Roch space* is the complex vector space
    $
      cal(L)(D) := {f in cal(M)(X)^* : op("div")(f) + D >= 0} union {0}, quad ell(D) := dim_CC cal(L)(D).
    $
] <p7-rs-def-divisors>

#theorem("Riemann\u{2013}Roch theorem for compact Riemann surfaces")[
  Let $X$ be a compact Riemann surface of genus $g$ with canonical divisor $K$. Then for every divisor $D in op("Div")(X)$, the spaces $cal(L)(D)$ and $cal(L)(K - D)$ are finite-dimensional and satisfy
  $
    ell(D) - ell(K - D) = deg(D) + 1 - g.
  $
  In particular, taking $D = 0$ gives $ell(K) = g$ (there are $g$ linearly independent holomorphic $1$-forms), and taking $D = K$ gives $deg(K) = 2 g - 2$.
] <p7-rs-thm-riemann-roch>

#reference-note[
  The analytic proof of @p7-rs-thm-riemann-roch identifies $ell(D) = dim H^0 (X, cal(O)(D))$ and $ell(K - D) = dim H^1 (X, cal(O)(D))$ via Serre duality (using Dolbeault cohomology and elliptic regularity for $overline(partial)$), and evaluates the Euler characteristic $chi(cal(O)(D)) = deg(D) + 1 - g$ by induction on $deg(D)$ from the short exact sequence $0 -> cal(O)(D - p) -> cal(O)(D) -> CC_p -> 0$; see Forster, *Lectures on Riemann Surfaces*, #("\u{00A7}")#("\u{00A7}")16--17, and Miranda, *Algebraic Curves and Riemann Surfaces*, Ch. VI.
] <p7-rs-ref-rr>

#corollary("Existence of nonconstant meromorphic functions and projective embedding")[
  On any compact Riemann surface $X$ of genus $g$:
  + For every point $p in X$, $ell((g + 1) p) >= 2$, so there exists a nonconstant meromorphic function having a single pole at $p$ of order at most $g + 1$.
  + Whenever $deg(D) >= 2 g + 1$, the linear system $|D|$ separates points and tangent vectors, embedding $X$ biholomorphically as a smooth projective algebraic curve in $PP^(deg(D) - g)(CC)$ (#part-ref(<ag-unit-projective>, [Part X Chapter 8])).
] <p7-rs-cor-embedding>

#proof[
  Since $ell(K - D) >= 0$, @p7-rs-thm-riemann-roch gives $ell((g + 1) p) >= (g + 1) + 1 - g = 2$; because the constant functions form a $1$-dimensional subspace of $cal(L)((g + 1) p)$, a nonconstant element exists. For $deg(D) >= 2 g + 1$ and any $p, q in X$ (possibly $p = q$), $deg(K - (D - p - q)) = 2 g - 2 - deg(D) + 2 <= -1 < 0$, so $ell(K - (D - p - q)) = 0$ and similarly for $D - p$ and $D$. Hence $ell(D - p - q) = ell(D) - 2$, ensuring sections of $cal(O)(D)$ separate both distinct points ($p != q$) and tangent directions ($p = q$).
  Also $ell(D - p) = ell(D) - 1$, so the linear system has no base points, and $ell(D) = deg(D) + 1 - g$ gives the stated target dimension. The resulting holomorphic embedding has closed analytic image by compactness; by Chow's theorem, this image is algebraic and is smooth.
] <p7-rs-proof-embedding>

== The Uniformization Theorem and Constant-Curvature Geometry <p7-rs-sec-uniformization>

In @cha-c03, the Riemann mapping theorem classifies every proper simply connected open subset of $CC$ as biholomorphic to the unit disk $DD tilde.eq HH$. The *Uniformization Theorem* removes the planar embedding assumption completely and classifies *all* simply connected Riemann surfaces.

#theorem("Koebe\u{2013}Poincar\u{00E9} Uniformization Theorem")[
  Every simply connected Riemann surface $tilde(X)$ is biholomorphic to exactly one of the following three model spaces:
  + the Riemann sphere $hat(CC)$ *(elliptic / spherical)*,
  + the complex plane $CC$ *(parabolic / Euclidean)*,
  + the upper half-plane $HH tilde.eq DD$ *(hyperbolic)*.
] <p7-rs-thm-uniformization>

#reference-note[
  The classical proof constructs a Green function or harmonic exhaustion via Perron's method (extending the Dirichlet problem of @cha-c03); see Ahlfors, *Conformal Invariants*, Ch. 10, and Farkas--Kra, *Riemann Surfaces*, Ch. IV. The three models are pairwise non-biholomorphic: $hat(CC)$ is compact whereas $CC$ and $HH$ are not, and Liouville's theorem (@cha-c02) forbids any biholomorphism between $CC$ and the bounded disk $DD tilde.eq HH$.
] <p7-rs-ref-uniformization>

#corollary("Uniformization of arbitrary Riemann surfaces and constant curvature")[
  Every Riemann surface $X$ is biholomorphic to a quotient $Gamma backslash tilde(X)$, where $tilde(X) in {hat(CC), CC, HH}$ is its universal cover (#part-ref(<co4-unit-topology>, [Part V Chapter 3])) and $Gamma tilde.eq pi_1 (X)$ is a discrete subgroup of $op("Aut")(tilde(X))$ acting freely and properly discontinuously.
  Moreover, $X$ admits a complete conformal Riemannian metric of constant Gaussian curvature $K in {+1, 0, -1}$ (#part-ref(<dg-ch05>, [Part IX Chapter 5])):
  + *$K = +1$ (spherical)*: only $X tilde.eq hat(CC)$ (genus $0$);
  + *$K = 0$ (flat)*: $CC$, $CC^*$, and complex tori $CC slash Lambda$ (genus $1$);
  + *$K = -1$ (hyperbolic)*: every other Riemann surface, including every compact surface of genus $g >= 2$, whose universal cover $HH$ carries the Poincar#("\u{00E9}") metric $dif s^2 = (dif x^2 + dif y^2) slash y^2$ invariant under $op("Aut")(HH) = op("PSL")_2 (RR)$.

  The complete metric of curvature $-1$ is unique. The flat metric is unique up to positive constant scale, and the curvature-$1$ metric is unique up to pullback by a biholomorphic automorphism of $hat(CC)$.
] <p7-rs-cor-trichotomy>

#proof[
  By covering-space theory, the universal cover $pi : tilde(X) -> X$ inherits a unique Riemann surface structure making $pi$ locally biholomorphic, and deck transformations act freely and properly discontinuously as biholomorphisms of $tilde(X)$. By @p7-rs-thm-uniformization, $tilde(X) in {hat(CC), CC, HH}$.
  + Every $gamma in op("Aut")(hat(CC)) = op("PSL")_2 (CC)$ fixes a point of $hat(CC)$ (its eigenvectors in $CC^2$), so only $Gamma = {1}$ acts freely. The sphere itself carries the round metric of curvature $1$.
  + Every fixed-point-free $gamma in op("Aut")(CC) = {z |-> a z + b : a != 0}$ has $a = 1$, hence is a translation; discrete translation groups have rank $0$, $1$, or $2$, giving $CC$, $CC^*$, or a torus $CC slash Lambda$. The Euclidean metric descends to each quotient as a complete flat metric.
  + Every $gamma in op("Aut")(HH) = op("PSL")_2 (RR)$ is an isometry of the complete curvature-$(-1)$ Poincar#("\u{00E9}") metric $dif s^2 = |dif z|^2 slash (op("Im") z)^2$, which therefore descends to a complete constant-curvature $(-1)$ metric on $Gamma backslash HH$. For compact $X$ of genus $g$, Gauss--Bonnet $integral_X K dif A = 2 pi (2 - 2 g)$ confirms $g = 0$ ($K > 0$), $g = 1$ ($K = 0$), and $g >= 2$ ($K < 0$).

  For uniqueness, lift any such complete metric to the universal cover. By the simply connected space-form classification, the lift is the pullback of the standard metric of its curvature by an orientation-preserving isometry to the corresponding model, hence by a biholomorphism. On $HH$ every biholomorphism preserves the standard metric, and on $CC$ every biholomorphism scales it by a positive constant. On the sphere this gives uniqueness up to biholomorphic pullback.
] <p7-rs-proof-trichotomy>

#data-table(
  (
    ([Elliptic ($g = 0$)], [$hat(CC) = PP^1 (CC)$], [$op("PSL")_2 (CC)$], [$K = +1$], [$PP^1$, rational curves]),
    ([Parabolic ($g = 1$)], [$CC$], [$CC times.r CC^*$], [$K = 0$], [$CC slash Lambda$, elliptic curves]),
    ([Hyperbolic ($g >= 2$)], [$HH tilde.eq DD$], [$op("PSL")_2 (RR)$], [$K = -1$], [$Gamma backslash HH$, higher-genus curves]),
  ),
  header: ([*Type*], [*Universal cover*], [*Automorphisms*], [*Curvature*], [*Compact quotients*]),
)

== Automorphism Groups and Hurwitz's $84(g - 1)$ Bound <p7-rs-sec-hurwitz-bound>

The Riemann--Hurwitz formula produces one of the sharpest rigidity theorems in complex geometry: unlike $hat(CC)$ ($dim op("Aut") = 3$) and tori ($dim op("Aut") = 1$), every compact Riemann surface of genus $g >= 2$ has a *finite* automorphism group whose order is bounded by $84 (g - 1)$.

#theorem("Hurwitz's automorphism theorem")[
  If $X$ is a compact Riemann surface of genus $g >= 2$, then $op("Aut")(X)$ is finite, and every subgroup $G subset.eq op("Aut")(X)$ satisfies
  $
    |G| <= 84 (g - 1).
  $
  Equality holds iff the quotient $X slash G$ has genus $0$ and the quotient map $X -> X slash G$ branches over three points with ramification indices $(2, 3, 7)$ (first realized at $g = 3$ by the Klein quartic $x^3 y + y^3 z + z^3 x = 0$ with $|G| = 168 = |op("PSL")_2 (FF_7)|$).
] <p7-rs-thm-hurwitz-bound>

#proof[
  By @p7-rs-cor-trichotomy, every biholomorphism preserves the unique complete metric of curvature $-1$. Conversely, orientation-preserving isometries are biholomorphic, so $op("Aut")(X)$ is a compact Lie group by the isometry group theorem for compact Riemannian manifolds. Its Lie algebra injects into the real Lie algebra of holomorphic vector fields, which vanishes because the holomorphic tangent bundle has degree $2 - 2 g < 0$. Thus the group is discrete and compact, hence finite.

  The quotient $Y = X slash G$ is a compact Riemann surface of genus $g_0$, and the quotient map $pi : X -> Y$ has degree $N = |G|$. Over each branch point $q_i in Y$ ($i = 1, dots, r$), every preimage has the same stabilizer order $m_i >= 2$ (since $G$ acts transitively on the fiber), so there are $N slash m_i$ preimages each of ramification index $m_i$. Dividing @p7-rs-thm-riemann-hurwitz by $N$ yields
  $
    (2 g - 2) / N = 2 g_0 - 2 + sum_(i=1)^r (1 - 1 / m_i).
  $
  Since $g >= 2$, the left-hand side is strictly positive, so we minimize the positive quantity $Q := 2 g_0 - 2 + sum_(i=1)^r (1 - 1 slash m_i)$ over integers $g_0 >= 0$, $r >= 0$, and $m_i >= 2$:
  + If $g_0 >= 2$, then $Q >= 2$.
  + If $g_0 = 1$, then $Q > 0$ requires $r >= 1$, giving $Q >= 1 - 1 slash 2 = 1 slash 2$.
  + If $g_0 = 0$, then $r <= 2$ gives $Q < 0$; $r >= 5$ gives $Q >= -2 + 5 (1 slash 2) = 1 slash 2$; $r = 4$ requires at least one $m_i >= 3$, giving $Q >= -2 + 3 (1 slash 2) + 2 slash 3 = 1 slash 6$.
  + For $g_0 = 0$ and $r = 3$ with $2 <= m_1 <= m_2 <= m_3$, $Q = 1 - 1 slash m_1 - 1 slash m_2 - 1 slash m_3 > 0$. The case $m_1 = m_2 = 2$ is excluded since then $Q = -1 slash m_3 < 0$. If $m_1 >= 3$, the minimum positive value is $1 - 1 slash 3 - 1 slash 3 - 1 slash 4 = 1 slash 12$. If $m_1 = 2$ and $m_2 >= 4$, the minimum is $1 - 1 slash 2 - 1 slash 4 - 1 slash 5 = 1 slash 20$. If $m_1 = 2$ and $m_2 = 3$, then $m_3 >= 7$ gives the unique global minimum $Q = 1 - 1 slash 2 - 1 slash 3 - 1 slash 7 = 1 slash 42$.
  Hence $(2 g - 2) slash N >= 1 slash 42$, which rearranges to $N <= 84 (g - 1)$.
] <p7-rs-proof-hurwitz-bound>

#key-idea[
  *Four subjects, one object.* The category of compact connected Riemann surfaces with nonconstant holomorphic maps is equivalent to that of smooth projective integral curves over $CC$ with dominant morphisms, and contravariantly equivalent to that of finitely generated function fields of transcendence degree $1$ over $CC$ with $CC$-field embeddings. Combined with @p7-rs-cor-trichotomy, this connects topology ($g$), constant-curvature geometry, complex analysis ($cal(M)(X)$), and algebraic geometry ($op("Proj")$).
] <p7-rs-key-equivalence>

== Exercises <p7-rs-sec-exercises>

#exercise("Degree of a rational function")[
  Let $f(z) = P(z) slash Q(z)$ be a nonconstant rational function on $hat(CC)$ with coprime polynomials $P, Q in CC[z]$. Prove that $deg(f) = max(deg P, deg Q)$ and compute the ramification divisor of $f(z) = z^n + z^(-n)$ on $hat(CC)$ for an integer $n >= 1$.
] <p7-rs-ex-rational-degree>

#exercise("Genus of the Fermat curve")[
  Let $X_n subset.eq PP^2 (CC)$ be the smooth projective curve $x^n + y^n = z^n$ ($n >= 1$). By applying @p7-rs-thm-riemann-hurwitz to the projection $[x : y : z] |-> [x : z]$ onto $PP^1 (CC)$, prove the degree--genus formula $g(X_n) = (n - 1)(n - 2) slash 2$.
] <p7-rs-ex-fermat>

#exercise("Riemann\u{2013}Roch on the sphere and on a torus")[
  Verify @p7-rs-thm-riemann-roch explicitly for $X = hat(CC)$ ($g = 0$, $K = -2 infinity$) and show that on a complex torus $X = CC slash Lambda$ ($g = 1$, $K = 0$), the space $cal(L)(2 dot 0)$ is spanned by $1$ and the Weierstrass $pee$-function while $cal(L)(3 dot 0)$ is spanned by $1, pee, pee'$, yielding a cubic equation between $pee$ and $pee'$.
] <p7-rs-ex-rr-torus>

#exercise("Sharpness of Hurwitz's inequality")[
  Determine the maximum order of the automorphism group of a compact Riemann surface of genus $2$. First use the signature analysis in the proof of @p7-rs-thm-hurwitz-bound to show that a group of order greater than $48$ would have to have order $84$ and signature $(2, 3, 7)$. Use monodromy of the quotient map to show that such a group is a quotient of the $(2, 3, 7)$ triangle group. Show that this triangle group has trivial abelianization and that no group of order $84$ is perfect (use Sylow's theorems). Finally, show that the smooth compactification of $w^2 = z(z^4 - 1)$ attains the maximum by lifting the octahedral rotations of its six branch values.
] <p7-rs-ex-hurwitz-g2>

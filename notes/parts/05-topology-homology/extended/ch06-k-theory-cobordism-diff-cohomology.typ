#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Topological K-Theory, Cobordism, and Differential Cohomology <p5-note-k-cobordism-diff>

Singular cohomology (#part-ref(<co4-unit-homology>, [Part V, Chapter 4])) and de Rham cohomology (#part-ref(<dg-ch07>, [Part IX, Chapter 7])) capture fundamental algebraic-topological invariants through cochains and real differential forms---though ordinary cohomology does not determine homotopy type (for example, $S^3$ and the Poincar#("\u{00E9}") homology sphere share the same integral cohomology ring, and recovering rational homotopy type requires a commutative differential graded algebra / Sullivan minimal model under nilpotency and finite-type hypotheses). Three further structural questions in modern geometry and mathematical physics demand richer invariants. First, how do isomorphism classes of vector bundles over a compact space behave after stabilization? Answering this produces *topological K-theory*, a periodic generalized cohomology theory governed by Bott periodicity. Second, when are two closed manifolds with tangential structure (orientation, spin, or pin) boundaries of a compact manifold one dimension higher? Answering this produces *cobordism*, classified via Thom spectra and the Pontryagin--Thom isomorphism, whose Anderson dual classifies reflection-positive invertible topological phases and non-perturbative 't Hooft anomalies. Third, how do we retain *both* the integral topological class of a bundle or gerbe *and* its local differential-geometric connection and curvature? Answering this produces *differential cohomology* (Cheeger--Simons differential characters and Deligne cohomology), the mathematical home of higher gauge fields, Kalb--Ramond $B$-fields, Wess--Zumino terms, and Chern--Simons invariants.

Throughout this note we build directly on higher homotopy groups and fibrations (#part-ref(<p5-note-higher-homotopy>, [Extended Note 1])), spectral sequences (#part-ref(<p5-note-derived>, [Extended Note 3])), vector bundles, connections, and Chern--Weil characteristic classes (#part-ref(<dg-ch03>, [Part IX, Chapter 3]), #part-ref(<dg-extE-sec-holonomy-classes>, [Part IX, Extended Note 5])), and Clifford algebras, spinors, and the Atiyah--Singer index theorem (#part-ref(<dg-extD-sec-clifford>, [Part IX, Extended Note 4]), #part-ref(<p9-ih-sec-index>, [Part IX, Extended Note 7])).

== Complex and Real Topological K-Theory and Bott Periodicity <p5-kcd-sec-ktheory>

Fix a compact Hausdorff topological space $X$. Let $op("Vect")_CC(X)$ and $op("Vect")_RR(X)$ denote the sets of isomorphism classes of finite-rank complex and real vector bundles over $X$ (#part-ref(<dg-ch03>, [Part IX, Chapter 3])). Under Whitney direct sum $plus.o$ and tensor product $times.o$, both sets are commutative semirings with additive identity $[0]$ (the zero bundle) and multiplicative identity $[underline(CC)]$ or $[underline(RR)]$ (the trivial rank-$1$ bundle). To turn an abelian monoid $(M, +)$ into an abelian group universally, we form its Grothendieck completion.

#definition("Grothendieck completion and topological K-theory")[
  Let $(M, +)$ be a commutative monoid. Its *Grothendieck group* $K(M)$ is the quotient of $M times M$ by the equivalence relation $(a, b) tilde (a', b')$ iff there exists $c in M$ with $a + b' + c = a' + b + c$, with addition $[(a, b)] + [(c, d)] = [(a + c, b + d)]$ and canonical monoid map $iota : M -> K(M)$, $a |-> [(a, 0)]$.
  + For a compact Hausdorff space $X$, the *complex* and *real topological K-theory rings* are
    $
      K(X) := K(op("Vect")_CC(X)), quad K O(X) := K(op("Vect")_RR(X)),
    $
    with multiplication induced by $[E] dot.c [F] := [E times.o F]$. We write $[E] - [F]$ for $[(E, F)]$.
  + For a pointed compact Hausdorff space $(X, x_0)$, *reduced K-theory* is $tilde(K)(X) := ker(i^* : K(X) -> K({x_0}) tilde.equiv ZZ)$, where $i^*$ takes the fiber dimension at $x_0$, and similarly $tilde(K O)(X) := ker(K O(X) -> K O({x_0}) tilde.equiv ZZ)$. For a closed pair $(X, A)$, set $K(X, A) := tilde(K)(X slash A)$ with the convention $X slash emptyset := X_+ := X union.sq {+}$ (so $K(X, emptyset) = K(X)$), and for $n >= 0$ define the higher (negative-degree) K-groups via reduced suspension $Sigma^n X_+ := S^n and X_+$:
    $
      K^(-n)(X) := tilde(K)(Sigma^n X_+), quad K O^(-n)(X) := tilde(K O)(Sigma^n X_+).
    $
] <p5-kcd-def-ktheory>

#proposition("Universal property, stable isomorphism, and clutching on spheres")[
  Let $X$ be a compact Hausdorff space.
  + *(Universal property)* Every monoid homomorphism $phi : M -> A$ into an abelian group $A$ factors uniquely through $iota : M -> K(M)$ via $overline(phi)([(a, b)]) = phi(a) - phi(b)$.
  + *(Stable equivalence)* Every element of $K(X)$ has the form $[E] - [underline(CC)^m]$ for some bundle $E$ and integer $m >= 0$. Two complex bundles $E, F$ define the same class in $K(X)$ iff they are *stably isomorphic*, meaning $E plus.o underline(CC)^k tilde.equiv F plus.o underline(CC)^k$ for some $k >= 0$. The analogous statement holds for $K O(X)$ with $underline(RR)^k$.
  + *(Clutching on spheres)* For every $n >= 1$, writing $op("U") := limits(lim)_(arrow.r.long_r) op("U")(r)$ and $op("O") := limits(lim)_(arrow.r.long_r) op("O")(r)$ for the stable unitary and orthogonal groups, there are canonical group isomorphisms
    $
      tilde(K)(S^n) tilde.equiv pi_(n-1)(op("U")), quad tilde(K O)(S^n) tilde.equiv pi_(n-1)(op("O")).
    $
] <p5-kcd-prop-grothendieck>

#proof[
  *(1)* If $(a, b) tilde (a', b')$, pick $c in M$ with $a + b' + c = a' + b + c$. Applying $phi$ and canceling $phi(c)$ in the group $A$ gives $phi(a) - phi(b) = phi(a') - phi(b')$, so $overline(phi)$ is well-defined; additivity and uniqueness are immediate because $[(a, b)] = iota(a) - iota(b)$.

  *(2)* Since $X$ is compact Hausdorff, every vector bundle $F -> X$ admits a finite trivializing open cover and a subordinate partition of unity, yielding an injective bundle map $F arrow.r.hook underline(CC)^m$ for some $m >= 0$. Equipping $underline(CC)^m$ with the standard Hermitian metric gives an orthogonal complement $F^perp$ with $F plus.o F^perp tilde.equiv underline(CC)^m$. Hence $[E] - [F] = [E plus.o F^perp] - [underline(CC)^m]$. Moreover, $[E] = [F]$ in $K(X)$ iff $E plus.o G tilde.equiv F plus.o G$ for some bundle $G$; choosing $G^perp$ with $G plus.o G^perp tilde.equiv underline(CC)^k$ yields $E plus.o underline(CC)^k tilde.equiv F plus.o underline(CC)^k$. The real case is identical using a Euclidean metric.

  *(3)* Decompose $S^n = D^n_+ union_(S^(n-1)) D^n_-$ into two contractible hemispheres meeting along the equator $S^(n-1)$, and fix a basepoint $x_0 in S^(n-1)$. Any rank-$r$ complex bundle $E -> S^n$ is trivial over $D^n_+$ and $D^n_-$; fixing Hermitian trivializations encodes $E$ by a transition (*clutching*) map $g : S^(n-1) -> op("U")(r)$. Translating one trivialization by the constant matrix $g(x_0)^(-1)$ normalizes $g(x_0) = I$. Changing trivializations over $D^n_plus.minus$ replaces $g$ by $h_+ g h_-^(-1)$ with $h_plus.minus : D^n_plus.minus -> op("U")(r)$; since $op("U")(r)$ is path-connected, $h_plus.minus$ are homotopic to constant maps and then to $I$ (equivalently, $pi_1(op("U")(r))$ acts trivially on $pi_(n-1)(op("U")(r))$ because $op("U")(r)$ is a topological group, so based homotopy classes agree with free ones). Hence rank-$r$ complex bundles over $S^n$ are classified by $pi_(n-1)(op("U")(r))$ (including $n = 1$, where $S^0 = {x_0, x_1}$, $g(x_0) = I$, and $g(x_1) in op("U")(r)$ is path-connected to $I$, giving $pi_0(op("U")(r)) = 0$). Adding $underline(CC)$ corresponds to block inclusion $op("U")(r) arrow.r.hook op("U")(r + 1)$ ($g |-> g plus.o 1$), and by (2) passing to the direct limit identifies $tilde(K)(S^n) tilde.equiv limits(lim)_(arrow.r.long_r) pi_(n-1)(op("U")(r)) = pi_(n-1)(op("U"))$. For $K O$, normalizing orthogonal frames at $x_0$ again sets $g(x_0) = I$: for $n = 1$ ($S^0 = {x_0, x_1}$), the remaining matrix $g(x_1) in op("O")(r)$ is classified up to homotopy by its component $det g(x_1) in {plus.minus 1} tilde.equiv pi_0(op("O")(r)) tilde.equiv ZZ slash 2$; for $n >= 2$, $g$ lands in the identity component $op("SO")(r)$ and changing both frames by the same reflection conjugates $g$ by $pi_0(op("O")(r))$. Under stabilization $op("O")(r) arrow.r.hook op("O")(r + 1)$, a reflection in the extra coordinate commutes with $op("O")(r)$ and represents the non-identity component of $op("O")(r + 1)$, trivializing the conjugation action and yielding $tilde(K O)(S^n) tilde.equiv pi_(n-1)(op("O"))$ for all $n >= 1$.
]

The miracle of topological K-theory is that the stable homotopy groups of $op("U")$ and $op("O")$ are strictly periodic, turning $K^*$ and $K O^*$ into periodic generalized cohomology theories (satisfying all Eilenberg--Steenrod axioms of #part-ref(<co4-xf-sec-homology>, [Extended Note 4]) except the dimension axiom).

#theorem("Bott periodicity")[
  + *(Homotopy periodicity)* For all $k >= 0$, there are canonical isomorphisms
    $
      pi_(k + 2)(op("U")) tilde.equiv pi_k(op("U")), quad pi_(k + 8)(op("O")) tilde.equiv pi_k(op("O")),
    $
    realized on classifying spaces by homotopy equivalences $Omega^2 (ZZ times B op("U")) tilde.eq ZZ times B op("U")$ and $Omega^8 (ZZ times B op("O")) tilde.eq ZZ times B op("O")$.
  + *(External product isomorphism)* Let $H -> CC P^1 = S^2$ be the dual tautological (hyperplane) line bundle, and let $beta := [H] - [underline(CC)] in tilde(K)(S^2)$ be the *Bott generator*. For every compact Hausdorff space $X$, external tensor product induces a ring isomorphism
    $
      mu : K(X) times.o_ZZ K(S^2) arrow.r^(tilde.equiv) K(X times S^2), quad K(S^2) tilde.equiv ZZ[beta] slash (beta^2).
    $
    Equivalently, multiplication by $beta$ gives natural periodicity isomorphisms $tilde(K)(X) tilde.equiv tilde(K)(Sigma^2 X)$ and $K^(-n - 2)(X) tilde.equiv K^(-n)(X)$; in the real case, external product with the real Bott generator $beta_RR in tilde(K O)(S^8)$ gives $tilde(K O)(X) tilde.equiv tilde(K O)(Sigma^8 X)$ and $K O^(-n - 8)(X) tilde.equiv K O^(-n)(X)$.
] <p5-kcd-thm-bott>

#proof-sketch[
  Three complementary proofs illuminate different facets of the theorem, each relying on deep structural inputs beyond point-set bundle theory:
  + *Bott's Morse-theoretic proof (1959)* analyzes the energy functional on the based path space $Omega(op("U")(2 m); I, -I)$ of paths from $I$ to $-I$ in $op("U")(2 m)$ (homotopy equivalent to the loop space $Omega op("U")(2 m)$ via translation by a fixed path). The space of minimal geodesics from $I$ to $-I$ is the disjoint union $union.sq.big_(j=0)^(2 m) op("Gr")_j(CC^(2 m))$, indexed by the dimension $j$ of the $+i$-eigenspace at the midpoint (with $op("Gr")_m(CC^(2 m))$ the balanced component). Non-minimal geodesics in each component have Morse indices growing to infinity with $m$; passing to the componentwise stable limit (indexing components by $j - m in ZZ$) gives $Omega op("U") tilde.eq ZZ times B op("U")$, whence $Omega^2 op("U") tilde.eq op("U")$. In the real case, analyzing paths from $I$ to $-I$ in $op("O")(2 n)$ (even rank ensures $-I in op("SO")(2 n)$) and iterating minimal-geodesic spaces eight times traces the eight symmetric spaces $op("O") -> op("O") slash op("U") -> op("U") slash op("Sp") -> ZZ times B op("Sp") -> op("Sp") -> op("Sp") slash op("U") -> op("U") slash op("O") -> ZZ times B op("O")$.
  + *Atiyah--Bott's elementary complex proof (1964)* directly establishes $mu : K(X) times.o K(S^2) tilde.equiv K(X times S^2)$ by approximating any clutching function $f : X times S^1 -> op("GL")_r(CC)$ by a finite Laurent polynomial in $z in S^1 subset.eq CC$, multiplying by $z^N$ to make it polynomial, linearizing to degree $1$ via companion matrices (raising rank), and separating the spectral projections inside and outside $|z| = 1$ using a contour integral.
  + *Atiyah--Bott--Shapiro (1964)* link $tilde(K O)(S^n)$ to graded modules over the real Clifford algebras $op("Cl")_(n, 0)$ (#part-ref(<dg-extD-sec-clifford>, [Part IX, Extended Note 4])); the Morita periodicity $op("Cl")_(n + 8, 0) tilde.equiv op("Cl")_(n, 0) times.o_RR op("Mat")_(16)(RR)$ directly mirrors the $8$-fold periodicity of $K O$.
]

#data-table(
  (
    ([$pi_k(op("U")) = tilde(K)(S^(k+1))$], [$0$], [$ZZ$], [$0$], [$ZZ$], [$0$], [$ZZ$], [$0$], [$ZZ$]),
    ([$pi_k(op("O")) = tilde(K O)(S^(k+1))$], [$ZZ slash 2$], [$ZZ slash 2$], [$0$], [$ZZ$], [$0$], [$0$], [$0$], [$ZZ$]),
    ([$K O^(-k)(op("pt")) = tilde(K O)(S^k)$], [$ZZ$], [$ZZ slash 2$], [$ZZ slash 2$], [$0$], [$ZZ$], [$0$], [$0$], [$0$]),
  ),
  columns: (2.6fr, 0.7fr, 0.7fr, 0.55fr, 0.55fr, 0.55fr, 0.55fr, 0.55fr, 0.55fr),
  header: ([Group ($k mod 8$)], [$0$], [$1$], [$2$], [$3$], [$4$], [$5$], [$6$], [$7$]),
  align: center,
  size: 8.8pt,
  inset: 4pt,
)

Note the index shift carefully: $K O^0(op("pt")) = ZZ$ sits in the $k = 0$ column of the $K O^(-k)(op("pt"))$ row and corresponds to the $k = 7 mod 8$ column of the $pi_k(op("O"))$ row ($tilde(K O)(S^8) = pi_7(op("O")) = ZZ$). The generators of the low-degree reduced groups are reduced virtual bundles: $K O^(-1)(op("pt")) = tilde(K O)(S^1) = pi_0(op("O")) = ZZ slash 2$ is generated by $[L_"Mob"] - [underline(RR)]$ (the M#("\u{00F6}")bius line bundle minus $underline(RR)$), $K O^(-2)(op("pt")) = tilde(K O)(S^2) = ZZ slash 2$ is generated by $[H_RR] - [underline(RR)^2]$ (the underlying real rank-$2$ bundle of the complex Hopf line bundle minus $underline(RR)^2$, detected by its nonzero second Stiefel--Whitney class $w_2$), and $K O^(-4)(op("pt")) = tilde(K O)(S^4) = ZZ$ is generated by $[H_HH] - [underline(RR)^4]$ (the real rank-$4$ bundle underlying the quaternionic tautological line bundle over $HH P^1 = S^4$ minus $underline(RR)^4$).

== Chern Character, Spectral Sequences, and Physical Classifications <p5-kcd-sec-chern-ahss>

Because $K(X)$ is built from vector bundles while ordinary cohomology $H^*(X; ZZ)$ is built from cochains, comparing the two requires a ring homomorphism from $K(X)$ to cohomology. Individual Chern classes $c_k(E) in H^(2 k)(X; ZZ)$ obey the Whitney sum formula $c(E plus.o F) = c(E) c(F)$, which is multiplicative rather than additive on direct sums. Taking the exponential of the formal Chern roots converts Whitney sums into sums and tensor products into products.

#definition("Chern character")[
  Let $E -> X$ be a complex vector bundle of rank $r$ over a finite CW complex (or compact smooth manifold) $X$. By the *splitting principle*, there exists a space $p : F(E) -> X$ (the flag bundle of $E$) such that $p^* : H^*(X; QQ) -> H^*(F(E); QQ)$ is injective and $p^* E tilde.equiv L_1 plus.o dots.c plus.o L_r$ splits into complex line bundles with *Chern roots* $x_j := c_1(L_j) in H^2(F(E); QQ)$. The *Chern character* $op("ch")(E) in H^"even"(X; QQ) := plus.o.big_(m >= 0) H^(2 m)(X; QQ)$ is the unique class satisfying
  $
    p^* op("ch")(E) = sum_(j=1)^r exp(x_j) = r + sum_(j=1)^r x_j + 1 / 2 sum_(j=1)^r x_j^2 + 1 / 6 sum_(j=1)^r x_j^3 + dots.c
  $
  Expressed in the elementary symmetric polynomials $c_k(E) = e_k(x_1, dots, x_r)$ via Newton's identities, the low-degree terms are
  $
    op("ch")(E) = op("rk")(E) + c_1(E) + 1 / 2 (c_1(E)^2 - 2 c_2(E)) + 1 / 6 (c_1(E)^3 - 3 c_1(E) c_2(E) + 3 c_3(E)) + dots.c
  $
  When $E -> M$ is a smooth Hermitian bundle with connection $nabla$ and curvature $F_nabla in Omega^2(M; op("End")(E))$, Chern--Weil theory (#part-ref(<dg-extE-sec-holonomy-classes>, [Part IX, Extended Note 5])) represents $op("ch")(E)$ in de Rham cohomology by the closed mixed-degree differential form $op("ch")(E, nabla) = op("tr")(exp((i F_nabla) / (2 pi)))$.
] <p5-kcd-def-chern-char>

#proposition("Ring homomorphism property of the Chern character")[
  The Chern character descends uniquely to a natural homomorphism of commutative rings
  $
    op("ch") : K(X) -> H^"even"(X; QQ),
  $
  and extends via suspension to $op("ch") : K^(-1)(X) -> H^"odd"(X; QQ)$.
] <p5-kcd-prop-ch-ring>

#proof[
  For any two complex vector bundles $E, F -> X$, pass to the iterated flag bundle $p : F(E) times_X F(F) -> X$, on which $p^*$ is injective on rational cohomology and $p^* E tilde.equiv plus.o.big_(i=1)^r L_i$, $p^* F tilde.equiv plus.o.big_(j=1)^s M_j$ split completely with Chern roots $x_i = c_1(L_i)$ and $y_j = c_1(M_j)$. Then $p^*(E plus.o F) tilde.equiv (plus.o.big_i L_i) plus.o (plus.o.big_j M_j)$ has Chern roots ${x_i} union.sq {y_j}$, so
  $
    p^* op("ch")(E plus.o F) = sum_(i=1)^r exp(x_i) + sum_(j=1)^s exp(y_j) = p^*(op("ch")(E) + op("ch")(F)).
  $
  Similarly, $p^*(E times.o F) tilde.equiv plus.o.big_(i, j) (L_i times.o M_j)$. Because $c_1(L_i times.o M_j) = c_1(L_i) + c_1(M_j) = x_i + y_j$ in $H^2$, and because even-degree cohomology classes commute under cup product, the exponential identity $exp(x_i + y_j) = exp(x_i) dot.c exp(y_j)$ holds in the finite-dimensional nilpotent algebra $H^(>= 2)(F(E) times_X F(F); QQ)$. Therefore,
  $
    p^* op("ch")(E times.o F) = sum_(i=1)^r sum_(j=1)^s exp(x_i + y_j) = (sum_(i=1)^r exp(x_i)) (sum_(j=1)^s exp(y_j)) = p^*(op("ch")(E) dot.c op("ch")(F)).
  $
  Injectivity of $p^*$ implies $op("ch")(E plus.o F) = op("ch")(E) + op("ch")(F)$ and $op("ch")(E times.o F) = op("ch")(E) dot.c op("ch")(F)$ on $X$. By the universal property of the Grothendieck group (@p5-kcd-prop-grothendieck), $op("ch")$ extends uniquely to a ring homomorphism $K(X) -> H^"even"(X; QQ)$. For $K^(-1)(X) = tilde(K)(Sigma X_+)$, composing $op("ch") : tilde(K)(Sigma X_+) -> tilde(H)^"even"(Sigma X_+; QQ)$ with the suspension isomorphism $tilde(H)^(2 m)(Sigma X_+; QQ) tilde.equiv H^(2 m - 1)(X; QQ)$ yields $op("ch") : K^(-1)(X) -> H^"odd"(X; QQ)$.
]

On the sphere $S^(2 n)$, $op("ch") : tilde(K)(S^(2 n)) -> tilde(H)^(2 n)(S^(2 n); QQ)$ is in fact an *integral* isomorphism onto $tilde(H)^(2 n)(S^(2 n); ZZ) tilde.equiv ZZ$: for $n = 1$, $op("ch")(beta) = op("ch")(H) - op("ch")(underline(CC)) = c_1(H) in H^2(S^2; ZZ)$ is the generator, and by Bott periodicity $tilde(K)(S^(2 n))$ is generated by the $n$-fold external product $beta^(times.o n)$ whose Chern character is $c_1(H)^(times.o n)$, the generator of $H^(2 n)(S^(2 n); ZZ)$. For general finite CW complexes, however, denominators appear in $op("ch")$, and integral K-theory can differ from integral cohomology by torsion. The precise bridge between ordinary cohomology and any generalized cohomology theory is the *Atiyah--Hirzebruch spectral sequence*, built from the skeletal filtration of $X$ using the filtered-complex machinery of #part-ref(<co4-xb-sec-spectral>, [Extended Note 3]).

#theorem("Atiyah--Hirzebruch spectral sequence and Chern character isomorphism")[
  Let $X$ be a finite CW complex and let $h^*$ be any generalized cohomology theory (such as $K^*$, $K O^*$, or cobordism cohomology).
  + *(AHSS)* Filtering $X$ by its skeletons $emptyset = X^(-1) subset.eq X^0 subset.eq X^1 subset.eq dots.c subset.eq X^N = X$ produces a strongly convergent cohomological spectral sequence
    $
      E_2^(p, q) tilde.equiv H^p(X; h^q(op("pt"))) ==> h^(p + q)(X),
    $
    with differentials $d_r : E_r^(p, q) -> E_r^(p + r, q - r + 1)$ satisfying $d_r^2 = 0$.
  + *(Complex K-theory differentials)* For $h^* = K^*$, the coefficient ring is $K^*(op("pt")) = ZZ[beta, beta^(-1)]$ with $deg(beta) = -2$, so $E_2^(p, q) = H^p(X; ZZ)$ for $q$ even and $0$ for $q$ odd. Consequently every even differential $d_(2 k)$ vanishes; the first possibly nonzero differential is $d_3 : H^p(X; ZZ) -> H^(p + 3)(X; ZZ)$, which equals the integral Steenrod operation $op("Sq")^3_ZZ = beta_"Bock" compose op("Sq")^2 compose rho_2$ (reduction mod $2$, followed by the Steenrod square $op("Sq")^2$, followed by the integral Bockstein).
  + *(Rational collapse and Chern character isomorphism)* After tensoring with $QQ$, every differential $d_r times.o op("id")_QQ$ ($r >= 2$) in the $K^*$-AHSS vanishes, and the Chern character induces a natural ring isomorphism in even degree and a natural group isomorphism in odd degree (equivalently, a $ZZ slash 2$-graded ring isomorphism $K^*(X) times.o_ZZ QQ arrow.r^(tilde.equiv) H^*(X; QQ)$):
    $
      op("ch") times.o op("id")_QQ : K^0(X) times.o_ZZ QQ arrow.r^(tilde.equiv) H^"even"(X; QQ), quad K^(-1)(X) times.o_ZZ QQ arrow.r^(tilde.equiv) H^"odd"(X; QQ).
    $
] <p5-kcd-thm-ahss>

#proof-sketch[
  *(1)* The exact couple formed by $D_1^(p, q) = h^(p + q)(X^p)$ and $E_1^(p, q) = h^(p + q)(X^p, X^(p - 1))$ arises from the long exact sequences of the pairs $(X^p, X^(p - 1))$. Because $X^p slash X^(p - 1) tilde.equiv or.big_alpha S^p$ is a finite wedge of $p$-spheres, excision and suspension identify $E_1^(p, q) tilde.equiv C^p_"cell"(X; h^q(op("pt")))$, with $d_1$ matching the cellular coboundary map. Hence $E_2^(p, q) tilde.equiv H^p(X; h^q(op("pt")))$. Because $X$ is finite-dimensional, the filtration is finite and the spectral sequence converges strongly to the associated graded of $h^(p + q)(X)$.

  *(2)* Since $E_2^(p, q) = 0$ for odd $q$, any differential $d_(2 k)$ of bidegree $(2 k, 1 - 2 k)$ either starts or lands in an odd row and must vanish. Identifying $d_3 = op("Sq")^3_ZZ$ requires computing the first $k$-invariant of the connective complex K-theory spectrum $k u$ (Atiyah--Hirzebruch 1961).

  *(3)* The Chern character is a natural transformation of $ZZ$-graded cohomology theories $op("ch") : K^*(-) times.o QQ -> H^*(-; QQ[beta, beta^(-1)])$ into $2$-periodic rational cohomology (with $deg(beta) = -2$, so $H^n(X; QQ[beta, beta^(-1)]) = plus.o.big_(m in ZZ) H^(n + 2 m)(X; QQ)$). On $X = op("pt")$ (and hence on every sphere $S^n$), $op("ch") times.o op("id")_QQ$ is an isomorphism. By induction over the finite cell attachment sequence of $X$ and the five lemma applied to Mayer--Vietoris / cofibration long exact sequences, $op("ch") times.o op("id")_QQ : K^*(X) times.o QQ -> H^*(X; QQ[beta, beta^(-1)])$ is an isomorphism for every finite CW complex $X$. Comparing the finite total rational ranks of $E_2 times.o QQ$ and $E_infinity times.o QQ$ in each of the two periodicity classes $p + q equiv 0, 1 mod 2$ forces all rational differentials $d_r times.o op("id")_QQ$ ($r >= 2$) to vanish (equivalently, every differential $d_r$ in the integral $K^*$-AHSS is torsion).
]

*Bloch--Floquet bands and the Fermi bundle.* Let $H$ be a translation-invariant
one-particle Hamiltonian on $ell^2(ZZ^d; CC^N)$ with finite hopping range:
$(H psi)(n) = sum_(r in ZZ^d) A_r psi(n - r)$, with only finitely many nonzero
matrices $A_r$ and $A_(-r) = A_r^*$ for self-adjointness. The lattice Fourier
series $hat(psi)(k) = sum_n e^(i k dot n) psi(n)$ for finitely supported $psi$
extends to a unitary transform with normalized Haar measure on the Brillouin
torus $T^d = (RR slash 2 pi ZZ)^d$. A shift by $r$ becomes multiplication by
$e^(i k dot r)$, so the transformed operator acts fiberwise by the Hermitian
Bloch matrices
$
  H(k) = sum_r A_r e^(i k dot r).
$
Their ordered eigenvalues are the energy bands; crossings within the occupied
bands need not be excluded. A common Fermi gap means that for some $delta > 0$
and all $k$, $op("spec")(H(k)) inter (mu - delta, mu + delta) = emptyset$.
Then $P(k) = bold(1)_((-infinity, mu))(H(k))$ is a smooth orthogonal
projector: it is the Riesz integral of $(z I - H(k))^(-1)$ around the occupied
spectrum on one fixed contour. Its images form the constant-rank occupied bundle
$E -> T^d$, even if individual occupied bands do not form line bundles.

For $d = 2$ orient $T^2$ by the ordered coordinates $(k_x, k_y)$. The connection
$P dif$ has curvature $F = P (dif P) and (dif P)$ on $E$, giving the integer
$
  nu = chevron.l c_1(E), [T^2] chevron.r
     = i/(2 pi) integral_(T^2)
        op("tr")(P [partial_(k_x) P, partial_(k_y) P]) dif k_x dif k_y.
$
Here the bracket in the trace is the matrix commutator; the sign is fixed by
the Chern--Weil convention $c_1 = [i op("tr")(F)/(2 pi)]$. Since $c_1$ is
additive and vanishes on trivial bundles, $nu$ depends only on the reduced
K-class of $E$. This is the two-dimensional class A integer below.

*Integer Hall conductance (TKNN).* At zero temperature for noninteracting
particles of charge $-e$ ($e > 0$), fill all states below $mu$. The bulk Kubo
response has $sigma_(y x) = (e^2/h) nu$ and $sigma_(x y) = -sigma_(y x)$,
where $h$ is Planck's constant and $sigma_(a b)$ is the current density
along $a$ per electric field along $b$.
Thus a nonzero $nu$ gives a Chern insulator without imposing any anti-unitary
symmetry. Reversing the torus orientation reverses the signed Chern number.
See [TKNN] for the original magnetic Bloch band formula.

*Bulk--edge correspondence (clean half-space).* Keep $n_x >= 0$ and compress
$H$ to those sites (discard hoppings across the cut). Partial Fourier transform
along $y$ with the same positive phase gives the loop $H_"edge"(k_y)$.
The bulk gap makes $H_"edge"(k_y) - mu$ a self-adjoint Fredholm loop. Its
spectral flow as $k_y$ increases once around the circle is $nu$, counting
upward crossings through $mu$ positively and downward crossings negatively
(with multiplicity for transverse crossings). Traversing the loop backwards
reverses the sign. This is the hard-wall case of [Hayashi-BE], Theorem 4.7
in arXiv v2 (see Remark 4.3 and Definition 4.5 for the two index signs).

#remark("Altland--Zirnbauer ten-fold way and D-brane charges")[
  Two landmark physical classifications are direct consequences of Bott periodicity (@p5-kcd-thm-bott):
  + *(Topological insulators and superconductors)* Consider a free-fermion gapped Bloch Hamiltonian $H(k)$ over a $d$-dimensional Brillouin torus $T^d$, restricting to *stable strong* topological invariants via reduced groups on the compactified momentum sphere (discarding weak lower-dimensional invariants on $T^d$). Anti-unitary time-reversal $T$ ($T^2 = plus.minus 1$), anti-unitary particle-hole $C$ ($C^2 = plus.minus 1$), and unitary chiral antisymmetry $S$ ($S^2 = 1$, which is an independent symmetry in class AIII and proportional to $T C$ with phase fixed so $S^2 = 1$ whenever both $T$ and $C$ are present) partition gapped Hamiltonians into exactly *ten Altland--Zirnbauer symmetry classes*: $2$ complex classes (no anti-unitary symmetries) and $8$ real classes. By Kitaev's K-theory classification (2009) and Freed--Moore's twisted equivariant refinement (2013), the Clifford-algebra grading of the symmetries shifts the degree by an integer $s$. Strong phases in spatial dimension $d$ are classified by $tilde(K)^(-s)(S^d) tilde.equiv K^(-s - d)(op("pt")) tilde.equiv K^(d - s)(op("pt"))$ (complex, using $2$-fold Bott periodicity) and by Atiyah's Real K-theory $tilde(K R)^(-s)(S^(0, d)) tilde.equiv K O^(d - s)(op("pt")) = K O^(-(s - d))(op("pt"))$ (real, period $8$). Here $S^(0, d)$ denotes the one-point compactification of $i RR^d$ with the momentum-reversal involution $k |-> -k$ (denoted $S^(d, 1)$ in Atiyah's original $RR^(p, q) = RR^q plus.o i RR^p$ convention); momentum reversal shifts degree by $+d$ via Atiyah's $(1, 1)$-periodicity, so the table shifts diagonally by $1$ as $d$ increases.
  + *(D-brane charges in string theory)* In Type II superstring theory on a spacetime $X$ with vanishing integral Neveu--Schwarz $3$-class $[H] = 0 in H^3(X; ZZ)$ (note that torsion classes in $H^3(X; ZZ)$ still twist K-theory even when the curvature form vanishes), Ramond--Ramond charges of stable D-branes (modulo brane--antibrane creation and annihilation, which is literally the Grothendieck equivalence $[E] - [F] = [E plus.o G] - [F plus.o G]$!) are classified by $K^0(X)$ in Type IIB (even-codimension Chan--Paton bundles) and $K^(-1)(X)$ in Type IIA, while Type I orientifold D-branes are classified by $K O(X)$---using compactly supported K-theory $K_"cpt"^*(X)$ (or relative K-theory $K^*(X, partial X)$) on non-compact spacetimes to enforce finite-energy decay at infinity (Minasian--Moore 1997; Witten 1998). When $[H] != 0 in H^3(X; ZZ)$, the Freed--Witten anomaly twists the Chan--Paton bundles into *twisted K-theory* $K_H^*(X)$, where the first AHSS differential shifts to $d_3(x) = op("Sq")^3_ZZ(x) + [H] smile x$.
] <p5-kcd-rem-az-dbranes>

#data-table(
  (
    ([A], [$0$], [$0$], [$0$], [$K^d(op("pt"))$], [$0$], [$ZZ$ (TKNN Chern)], [$0$]),
    ([AIII], [$0$], [$0$], [$1$], [$K^(d - 1)(op("pt"))$], [$ZZ$ (SSH winding)], [$0$], [$ZZ$]),
    ([AI], [$+1$], [$0$], [$0$], [$K O^d(op("pt"))$], [$0$], [$0$], [$0$]),
    ([BDI], [$+1$], [$+1$], [$1$], [$K O^(d - 1)(op("pt"))$], [$ZZ$ (chiral wire)], [$0$], [$0$]),
    ([D], [$0$], [$+1$], [$0$], [$K O^(d - 2)(op("pt"))$], [$ZZ slash 2$ (Kitaev)], [$ZZ$ ($p + i p$)], [$0$]),
    ([DIII], [$-1$], [$+1$], [$1$], [$K O^(d - 3)(op("pt"))$], [$ZZ slash 2$], [$ZZ slash 2$], [$ZZ$ ($""^3 op("He")$-B)]),
    ([AII], [$-1$], [$0$], [$0$], [$K O^(d - 4)(op("pt"))$], [$0$], [$ZZ slash 2$ (Kane--Mele)], [$ZZ slash 2$ (3D TI)]),
    ([CII], [$-1$], [$-1$], [$1$], [$K O^(d - 5)(op("pt"))$], [$2 ZZ$], [$0$], [$ZZ slash 2$]),
    ([C], [$0$], [$-1$], [$0$], [$K O^(d - 6)(op("pt"))$], [$0$], [$2 ZZ$], [$0$]),
    ([CI], [$+1$], [$-1$], [$1$], [$K O^(d - 7)(op("pt"))$], [$0$], [$0$], [$2 ZZ$]),
  ),
  columns: (0.7fr, 0.55fr, 0.55fr, 0.45fr, 1.35fr, 1.25fr, 1.35fr, 1.2fr),
  header: ([Class], [$T^2$], [$C^2$], [$S$], [Group], [$d = 1$], [$d = 2$], [$d = 3$]),
  align: left,
  size: 8.3pt,
  inset: 3.8pt,
)

The entries written $2 ZZ$ in classes CII, C, and CI are abstractly isomorphic to $ZZ$; the notation $2 ZZ$ records the image of the forgetful / complexification map into ordinary complex Chern or winding normalization, arising from the fact that complexification $K O^(-4)(op("pt")) -> K U^(-4)(op("pt")) tilde.equiv K^0(op("pt")) = ZZ$ (identifying $K U^(-4) tilde.equiv K^0$ via complex Bott periodicity) is multiplication by $2$ (on $HH P^1 = S^4$, $op("ch")_2$ of the quaternionic tautological bundle is even). Crucially, K-theory classifies *non-interacting* fermionic phases; strong interactions can collapse $ZZ$-classifications to finite cyclic groups (such as $ZZ -> ZZ slash 8$ in $d = 1$ spatial dimension for class BDI and $ZZ -> ZZ slash 16$ in $d = 3$ spatial dimensions for class DIII), which leads directly to cobordism.

== Thom Spectra, Pontryagin--Thom Isomorphism, and Spin/Pin Cobordism <p5-kcd-sec-cobordism>

Rather than probing a space $X$ with vector bundles, *bordism* probes $X$ with smooth closed $d$-manifolds equipped with maps to $X$ and a prescribed tangential structure.

#definition("Tangential H-structures and bordism groups")[
  Let $rho_d : H_d -> op("O")(d)$ be a family of Lie group homomorphisms stabilizing to $rho : H -> op("O")$ (for example, $op("SO")$, $op("Spin")$, $op("Pin")^+$, $op("Pin")^-$, or $H = H' times G$ with trivial map on $G$). A *tangential $H$-structure* on a smooth $d$-manifold $M$ is a point in the homotopy fiber over the classifying map $tau_M : M -> B op("O")(d)$ of $T M$ along $B rho_d : B H_d -> B op("O")(d)$---that is, a lift $tilde(tau)_M : M -> B H_d$ together with a homotopy $B rho_d compose tilde(tau)_M tilde tau_M$, considered up to homotopy of lifts (or stably via $B H -> B op("O")$; stabilization is essential in dimension $d = 0$, where naive $op("SO")(0) = op("O")(0) = {1}$ misses the two stable orientations of a point, which are captured by $B op("SO") -> B op("O")$).
  + Two closed $d$-manifolds $(M_0, f_0)$ and $(M_1, f_1)$ equipped with tangential $H$-structures and continuous maps $f_i : M_i -> X$ are *$H$-bordant* if there exists a compact $(d + 1)$-manifold $W$ with boundary $partial W = M_0 union.sq overline(M)_1$ (where $overline(M)_1$ carries the opposite $H$-structure induced by the inward vs. outward normal), an $H$-structure on $W$ restricting to $M_0$ and $overline(M)_1$, and a continuous map $F : W -> X$ extending $f_0 union.sq f_1$.
  + Under disjoint union $union.sq$, the set of $H$-bordism classes forms an abelian group $Omega_d^H(X)$, with $Omega_d^H := Omega_d^H(op("pt"))$.
  + When $X = B G$ for a topological group $G$, $Omega_d^H(B G)$ classifies bordism classes of closed $d$-manifolds with tangential $H$-structure and a principal $G$-bundle $P -> M$ (up to bordism carrying an extending $G$-bundle over $W$).
] <p5-kcd-def-bordism>

For fermionic systems with orientation-reversing (time-reversal or reflection) symmetries, the two double covers $op("Pin")^+(d)$ and $op("Pin")^-(d)$ of $op("O")(d)$ arise from the two real Clifford algebras (#part-ref(<dg-extD-sec-clifford>, [Part IX, Extended Note 4])). Under the Part IX Clifford convention $v w + w v = -2 g(v, w) 1$ (so vectors of norm $+1$ square to $-1$ and vectors of norm $-1$ square to $+1$), $op("Pin")^+(d) subset.eq op("Cl")(RR^(0, d))$ is generated by unit vectors with $v^2 = +1$ (reflections lift to elements of square $+1$), whereas $op("Pin")^-(d) subset.eq op("Cl")(RR^(d, 0))$ is generated by unit vectors with $v^2 = -1$ (reflections lift to elements of square $-1$, corresponding to $R^2 = (-1)^F$ on fermions). Their topological obstructions are governed by the first two Stiefel--Whitney classes (#part-ref(<dg-extD-sec-stiefel-whitney>, [Part IX, Extended Note 4])).

#lemma("Stiefel--Whitney obstructions for Pin+ and Pin- structures")[
  Let $V -> M$ be a real vector bundle with Stiefel--Whitney classes $w_i(V) in H^i(M; ZZ slash 2)$ and determinant line bundle $det(V) := and.big^(op("rk") V) V$.
  + $V$ admits a $op("Pin")^-$-structure iff $V plus.o det(V)$ admits a $op("Spin")$-structure, which holds iff $w_2(V) + w_1(V)^2 = 0$.
  + $V$ admits a $op("Pin")^+$-structure iff $V plus.o det(V)^(plus.o 3)$ admits a $op("Spin")$-structure, which holds iff $w_2(V) = 0$.
  + For a smooth manifold $M$ with stable normal bundle $nu_M$ (so $T M plus.o nu_M$ is stably trivial), $w_2(nu_M) = w_2(T M) + w_1(T M)^2$. Hence $T M$ admits a tangential $op("Pin")^+$-structure iff $nu_M$ admits a normal $op("Pin")^-$-structure (and vice versa), and stable bundle inversion exchanges the corresponding spaces of structures.
] <p5-kcd-lem-pin-sw>

#proof[
  The determinant line bundle satisfies $w(det(V)) = 1 + w_1(V)$ in $H^*(M; ZZ slash 2)$. Recall that a real vector bundle $E$ admits a $op("Spin")$-structure iff $w_1(E) = 0$ and $w_2(E) = 0$. By the Whitney sum formula working modulo $2$:
  $
    w(V plus.o det(V)) = (1 + w_1 + w_2 + dots.c)(1 + w_1) = 1 + 2 w_1 + (w_2 + w_1^2) + dots.c = 1 + 0 + (w_2 + w_1^2) + dots.c
  $
  Hence $w_1(V plus.o det(V)) = 0$ automatically, and $w_2(V plus.o det(V)) = w_2(V) + w_1(V)^2$. For $V plus.o det(V)^(plus.o 3)$:
  $
    w(V plus.o det(V)^(plus.o 3)) = (1 + w_1 + w_2 + dots.c)(1 + w_1)^3 = (1 + w_1 + w_2 + dots.c)(1 + w_1 + w_1^2 + w_1^3) = 1 + 0 + w_2 + dots.c
  $
  since $w_1 + w_1 = 0$ and $w_1^2 + w_1^2 = 0$ modulo $2$. Group-theoretically, the stabilization homomorphisms $op("O")(d) -> op("SO")(d + 1)$, $A |-> A plus.o det(A)$, and $op("O")(d) -> op("SO")(d + 3)$, $A |-> A plus.o det(A) I_3$, lift uniquely to double covers identifying $op("Pin")^-(d)$ with the pullback of $op("Spin")(d + 1)$ (since a reflection $op("diag")(-1, 1, dots, 1)$ maps to $op("diag")(-1, 1, dots, 1, -1)$, whose lift $e_1 e_(d+1) in op("Spin")(d + 1)$ squares to $(e_1 e_(d+1))^2 = -1$) and $op("Pin")^+(d)$ with the pullback of $op("Spin")(d + 3)$ (since $op("diag")(-1, 1, dots, 1)$ maps to $op("diag")(-1, 1, dots, 1, -1, -1, -1)$, whose lift $e_1 e_(d+1) e_(d+2) e_(d+3)$ has four mutually anticommuting factors of square $-1$, hence squares to $(-1)^6 (-1)^4 = +1$). Finally, $w(T M) w(nu_M) = 1$ expands in degrees $1$ and $2$ as $w_1(nu_M) = w_1(T M)$ and $w_2(nu_M) + w_1(T M) w_1(nu_M) + w_2(T M) = 0$, giving $w_2(nu_M) = w_2(T M) + w_1(T M)^2$. While this cohomology calculation establishes existence equivalence, the equivalence of *structures* follows from pulling back along the stable bundle-inversion involution $(-1) : B op("O") -> B op("O")$ ($V |-> -V$), which exchanges the homotopy fibers of $w_2 : B op("O") -> K(ZZ slash 2, 2)$ and $w_2 + w_1^2 : B op("O") -> K(ZZ slash 2, 2)$ (noting that identifying homotopy-fiber lifts with named double covers $op("Pin")^plus.minus(d)$ is canonical up to the cover automorphism $g |-> det(rho(g)) g$ on the orientation-reversing component).
]

As an immediate test, the total Stiefel--Whitney class of $RR P^n$ is $w(T RR P^n) = (1 + a)^(n + 1)$ where $a in H^1(RR P^n; ZZ slash 2)$ is the generator. Thus $RR P^2$ has $w(T RR P^2) = 1 + a + a^2$, so $w_2 = a^2 != 0$ while $w_2 + w_1^2 = 0$: $RR P^2$ admits a $op("Pin")^-$-structure (generating $Omega_2^(op("Pin")^-) = ZZ slash 8$) but no $op("Pin")^+$-structure. Conversely, $RR P^4$ has $w(T RR P^4) = 1 + a + a^4$, so $w_2 = 0$ while $w_2 + w_1^2 = a^2 != 0$: $RR P^4$ admits a $op("Pin")^+$-structure (generating $Omega_4^(op("Pin")^+) = ZZ slash 16$) but no $op("Pin")^-$-structure.

The computational engine of bordism is Thom's conversion of geometric cobordism into stable homotopy groups of *Thom spectra*.

#theorem("Thom spectra and the Pontryagin--Thom isomorphism")[
  For any real vector bundle $E -> B$ with Euclidean metric, its *Thom space* is the quotient $op("Th")(E) := D(E) slash S(E)$ of its unit disk bundle by its unit sphere bundle (the one-point compactification when $B$ is compact). Given a tangential structure $rho : H -> op("O")$, let $B H_n(N)$ be the pullback of $B H_n -> B op("O")(n)$ over the finite Grassmannian $op("Gr")_n(RR^(n + N))$, carrying the tautological rank-$n$ bundle $gamma_(n, N)$ and its rank-$N$ orthogonal complement $gamma_(n, N)^perp$ ($gamma_(n, N) plus.o gamma_(n, N)^perp = underline(RR)^(n + N)$). The rank-$n$ *Madsen--Tillmann spectrum* $M T H_n := (B H_n)^(-gamma_n)$ has $(n + N)$-th space $op("Th")(gamma_(n, N)^perp)$ with structure maps induced by $op("Th")(E plus.o underline(RR)) tilde.equiv Sigma op("Th")(E)$, and the stabilized tangential Thom spectrum is the colimit $M T H := limits(lim)_(arrow.r.long_n) Sigma^n M T H_n = limits(lim)_(arrow.r.long_n) Sigma^n (B H_n)^(-gamma_n)$ (whose $N$-th level at rank $n$ is $op("Th")(gamma_(n, N)^perp)$). For every topological space $X$ and every integer $d >= 0$, there is a natural *Pontryagin--Thom isomorphism*
  $
    op("PT") : Omega_d^H(X) arrow.r^(tilde.equiv) pi_d(M T H and X_+) = limits(lim)_(arrow.r.long_(n, N)) pi_(d + N)(op("Th")(gamma_(n, N)^perp) and X_+).
  $
  When $H$ is closed under stable normal reversal (such as $op("O")$, $op("SO")$, $op("Spin")$, $op("U")$), $M T H tilde.eq M H$ (the classical normal Thom spectrum built from $op("Th")(gamma_n)$); by @p5-kcd-lem-pin-sw, $M T op("Pin")^+ tilde.eq M op("Pin")^-$ and $M T op("Pin")^- tilde.eq M op("Pin")^+$.
] <p5-kcd-thm-pt>

#proof-sketch[
  Given a closed $d$-manifold $M$ with stable tangential $H$-structure and a continuous map $f : M -> X$, Whitney's embedding theorem embeds $M arrow.r.hook RR^(d + N)$ for $N >> d$ with rank-$N$ normal bundle $nu_M$, unique up to isotopy. A tubular neighborhood $U tilde.equiv D(nu_M) subset.eq RR^(d + N) subset.eq S^(d + N)$ yields the *Pontryagin--Thom collapse map* $c : S^(d + N) -> op("Th")(nu_M)$ sending $S^(d + N) without U$ to the basepoint. Stabilizing $T M$ to rank $n >= d$ via $(T M plus.o underline(RR)^(n - d)) plus.o nu_M tilde.equiv underline(RR)^(n + N)$, the tangential $H$-structure classifies $T M plus.o underline(RR)^(n - d)$ by a map $M -> B H_n(N)$ pulling back $gamma_(n, N)^perp$ to $nu_M$, giving a bundle map $op("Th")(nu_M) -> op("Th")(gamma_(n, N)^perp)$. Pairing with $f$ produces $S^(d + N) -> op("Th")(gamma_(n, N)^perp) and X_+$, whose class in the double colimit $limits(lim)_(arrow.r.long_(n, N)) pi_(d + N)(op("Th")(gamma_(n, N)^perp) and X_+)$ depends only on the $H$-bordism class of $(M, f)$ (applying the same construction to a bordism $W subset.eq RR^(d + N) times [0, 1]$ gives a homotopy). Conversely, given a representative $g : S^(d + N) -> op("Th")(gamma_(n, N)^perp) and X_+$, replace $B H_n(N)$ by a finite-dimensional smooth manifold model approximating its classifying space up to high dimension; on the preimage of the complement of the basepoint, $g$ factors into a map to $op("Th")(gamma_(n, N)^perp)$ and a continuous label to $X$. Smoothly approximating the Thom-space factor near its zero section and applying Thom's transversality theorem to the smooth zero section $B H_n(N) subset.eq op("Th")(gamma_(n, N)^perp)$ (keeping $X$ as a continuous target rather than requiring $B H_n(N) times X$ to be a smooth submanifold) yields a closed smooth $d$-manifold $M$ with normal bundle pulling back $gamma_(n, N)^perp$ and restricted continuous map $f : M -> X$, furnishing the inverse to $op("PT")$.
]

Combining the Pontryagin--Thom theorem with the Adams spectral sequence (for $2$-primary torsion) and the rational Hurewicz theorem yields the low-dimensional bordism groups central to geometry and physics:

#data-table(
  (
    ([$Omega_d^(op("SO"))$], [$ZZ$ ($op("pt")$)], [$0$], [$0$], [$0$], [$ZZ$ ($CC P^2$, $sigma$)]),
    ([$Omega_d^(op("Spin"))$], [$ZZ$ ($op("pt")$)], [$ZZ slash 2$ ($S^1_R$)], [$ZZ slash 2$ ($T^2_R$, $op("Arf")$)], [$0$], [$ZZ$ ($op("K3")$, $sigma slash 16$)]),
    ([$Omega_d^(op("Pin")^+)$], [$ZZ slash 2$ ($op("pt")$)], [$0$], [$ZZ slash 2$ ($K_R$)], [$ZZ slash 2$], [$ZZ slash 16$ ($RR P^4$, $xi slash 2$)]),
    ([$Omega_d^(op("Pin")^-)$], [$ZZ slash 2$ ($op("pt")$)], [$ZZ slash 2$ ($S^1_R$)], [$ZZ slash 8$ ($RR P^2$, $op("ABK")$)], [$0$], [$0$]),
  ),
  columns: (1.15fr, 1.0fr, 1.05fr, 1.35fr, 0.8fr, 1.4fr),
  header: ([Bordism], [$d = 0$], [$d = 1$], [$d = 2$], [$d = 3$], [$d = 4$]),
  align: left,
  size: 8.5pt,
  inset: 4pt,
)

Here $S^1_R$ denotes the circle with periodic (Ramond / non-bounding) spin structure, $T^2_R = S^1_R times S^1_R$ is detected by the mod-$2$ Arf invariant, $K_R$ is the Klein bottle equipped with the $op("Pin")^+$-structure whose orientation double cover is the doubly periodic spin torus $T^2_R$ (Witten 2016, #("\u{00A7}")3.2), $op("ABK") in ZZ slash 8$ is the Arf--Brown--Kervaire invariant, and $sigma$ is the Hirzebruch signature (divisible by $16$ on closed spin $4$-manifolds by Rokhlin's theorem, with the $op("K3")$ surface having $sigma(op("K3")) = -16$ and Dirac index $hat(A)(op("K3")) = 2$).

== Anderson Duality, Invertible Phases, and Non-Perturbative Anomalies <p5-kcd-sec-anderson-fh>

An *invertible topological quantum field theory* in spacetime dimension $d$ assigns a $1$-dimensional Hilbert space to every closed $(d - 1)$-manifold and a nonzero complex number $Z(M) in CC^times$ to every closed $d$-manifold $M$ with tangential structure $H$. Even under reflection positivity, an arbitrary invertible TQFT need not have unit-modulus partition functions or be bordism-invariant without a normalization/stability condition: for example, the $2$D Euler TQFT $Z(Sigma) = lambda^(chi(Sigma))$ with $lambda > 0$, $lambda != 1$ is reflection-positive and invertible, yet $Z(S^2) = lambda^2 != 1$ even though $S^2 = partial D^3$ bounds. Passing to *deformation classes* (dividing out continuous local deformations such as Euler counterterms) produces discrete unit-modulus bordism invariants $Omega_d^H -> op("U")(1) tilde.equiv RR slash ZZ$ in the strictly topological sector. However, framing-dependent and Chern--Simons-type invertible theories (such as the $2 + 1$D gravitational Chern--Simons term) are *not* purely topological on $d$-manifolds: their variation under metric deformations is governed by a characteristic polynomial in dimension $d + 1$. *Anderson duality* packages both the torsion phase invariants in degree $d$ and the integer-quantized topological terms in degree $d + 1$ into a single generalized cohomology theory.

#definition("Brown--Comenetz and Anderson duality")[
  Since $RR$ and $RR slash ZZ tilde.equiv op("U")(1)$ are divisible (hence injective) abelian groups, the contravariant functors $E |-> op("Hom")_ZZ(pi_n(E), RR)$ and $E |-> op("Hom")_ZZ(pi_n(E), RR slash ZZ)$ are exact on spectra and therefore representable by spectra $I_RR$ and $I_(RR slash ZZ)$ (*Brown--Comenetz dual*) via Brown representability, satisfying
  $
    I_RR^n(E) := [E, Sigma^n I_RR] tilde.equiv op("Hom")_ZZ(pi_n(E), RR), quad I_(RR slash ZZ)^n(E) := [E, Sigma^n I_(RR slash ZZ)] tilde.equiv op("Hom")_ZZ(pi_n(E), RR slash ZZ).
  $
  The quotient map $RR -> RR slash ZZ$ induces a map of spectra $I_RR -> I_(RR slash ZZ)$. The *Anderson dual spectrum* $I_ZZ$ is its homotopy fiber, fitting into the canonical fiber sequence
  $
    I_ZZ -> I_RR -> I_(RR slash ZZ) -> Sigma I_ZZ.
  $
] <p5-kcd-def-anderson>

#proposition("Universal coefficient sequence for Anderson duality")[
  For every spectrum $E$ and every integer $n in ZZ$, there is a natural short exact sequence
  $
    0 -> op("Ext")^1_ZZ(pi_(n - 1)(E), ZZ) -> I_ZZ^n(E) -> op("Hom")_ZZ(pi_n(E), ZZ) -> 0.
  $
  When $pi_n(E)$ and $pi_(n - 1)(E)$ are finitely generated abelian groups, this sequence splits (non-canonically) and there is a canonical isomorphism $op("Ext")^1_ZZ(pi_(n - 1)(E), ZZ) tilde.equiv op("Hom")_ZZ(op("Tor")(pi_(n - 1)(E)), RR slash ZZ)$.
] <p5-kcd-prop-anderson-ucs>

#proof[
  Applying the cohomological functor $[E, Sigma^bullet(-)]$ to the fiber sequence $I_ZZ -> I_RR -> I_(RR slash ZZ)$ produces the long exact sequence
  $
    dots.c -> I_RR^(n - 1)(E) ->^(q_(n - 1)) I_(RR slash ZZ)^(n - 1)(E) -> I_ZZ^n(E) -> I_RR^n(E) ->^(q_n) I_(RR slash ZZ)^n(E) -> dots.c
  $
  Hence $I_ZZ^n(E)$ sits in the short exact sequence $0 -> op("coker")(q_(n - 1)) -> I_ZZ^n(E) -> ker(q_n) -> 0$. For any abelian group $A$, applying $op("Hom")_ZZ(A, -)$ to the injective resolution $0 -> ZZ -> RR -> RR slash ZZ -> 0$ (#part-ref(<co4-u3-sec-ext-tor>, [Part V, Chapter 5])) yields the exact sequence
  $
    0 -> op("Hom")_ZZ(A, ZZ) -> op("Hom")_ZZ(A, RR) ->^(q_A) op("Hom")_ZZ(A, RR slash ZZ) -> op("Ext")^1_ZZ(A, ZZ) -> 0,
  $
  using $op("Ext")^1_ZZ(A, RR) = 0$ since $RR$ is divisible. Taking $A = pi_n(E)$ identifies $ker(q_n) tilde.equiv op("Hom")_ZZ(pi_n(E), ZZ)$, and taking $A = pi_(n - 1)(E)$ identifies $op("coker")(q_(n - 1)) tilde.equiv op("Ext")^1_ZZ(pi_(n - 1)(E), ZZ)$, establishing exactness for arbitrary $E$. When $pi_n(E)$ is finitely generated, $op("Hom")_ZZ(pi_n(E), ZZ)$ is free abelian, so the sequence splits. For any finitely generated abelian group $A$, restriction along $op("Tor")(A) arrow.r.hook A$ gives a surjection $op("Hom")_ZZ(A, RR slash ZZ) arrow.r.twohead op("Hom")_ZZ(op("Tor")(A), RR slash ZZ)$ (since $RR slash ZZ$ is divisible); a character $A -> RR slash ZZ$ vanishes on $op("Tor")(A)$ iff it factors through the free abelian group $A slash op("Tor")(A)$, iff it lifts to $op("Hom")_ZZ(A, RR)$, i.e., iff it lies in $op("im")(q_A)$. Hence restriction induces the canonical isomorphism $op("Ext")^1_ZZ(A, ZZ) tilde.equiv op("coker")(q_A) tilde.equiv op("Hom")_ZZ(op("Tor")(A), RR slash ZZ)$.
]

#theorem("Freed--Hopkins classification of reflection-positive invertible phases")[
  Let $rho_n : H_n -> op("O")(n)$ be a compact Lie Wick-rotatable symmetry type (such as $op("SO")$, $op("Spin")$, $op("Pin")^plus.minus$, or an extension by a compact Lie internal symmetry group $G$). Define the Anderson-dual cobordism group
  $
    op("TP")_d(H) := [M T H, Sigma^(d + 1) I_ZZ] = I_ZZ^(d + 1)(M T H).
  $
  By @p5-kcd-prop-anderson-ucs and @p5-kcd-thm-pt, $op("TP")_d(H)$ fits into the split short exact sequence
  $
    0 -> op("Hom")(op("Tor")(Omega_d^H), op("U")(1)) -> op("TP")_d(H) -> op("Hom")(Omega_(d + 1)^H, ZZ) -> 0.
  $
  Under the cobordism hypothesis and reflection positivity: (i) the torsion subgroup $op("Hom")(op("Tor")(Omega_d^H), op("U")(1))$ classifies deformation classes of *discrete (ordinary) reflection-positive extended invertible TQFTs* (Freed--Hopkins, Theorem 1.1), modeling finite-order *symmetry-protected topological (SPT) phases*; and (ii) the full group $op("TP")_d(H)$ classifies deformation classes in Freed--Hopkins's *continuous topological model* of reflection-positive invertible phases (Theorem 8.40), and is conjectured to classify deformation classes of general (not necessarily topological) reflection-positive invertible QFTs, with the free quotient $op("Hom")(Omega_(d + 1)^H, ZZ)$ encoding integer-quantized topological terms (such as Chern--Simons levels and chiral central charges).
] <p5-kcd-thm-fh>

#proof-sketch[
  Freed and Hopkins (2021) model a Wick-rotated $d$-dimensional reflection-positive invertible theory as a symmetric monoidal functor from the $(infinity, d)$-category $op("Bord")_d^H$ of $H$-bordisms to an invertible target equipped with a $ZZ slash 2$ reflection involution. Extending Galatius--Madsen--Tillmann--Weiss via the cobordism hypothesis, they identify the classifying space of the fixed-rank bordism category as $|op("Bord")_d^H| tilde.eq Omega^infinity Sigma^d M T H_d$ (Theorem 5.12). Imposing stabilization $M T H_d -> M T H$ and reflection positivity aligns the target involution with the canonical Pontryagin--Anderson dual (Theorem 8.20), yielding the torsion subgroup $[M T H, Sigma^d I_(op("U")(1))]_"tor" tilde.equiv op("Hom")(op("Tor")(Omega_d^H), op("U")(1))$ for discrete invertible TQFTs (Theorem 1.1) and the full group $[M T H, Sigma^(d + 1) I_ZZ]$ in their continuous topological model after dividing out continuous local counterterms in $I_RR^d(M T H)$ (Theorem 8.40). Evaluating $[M T H, Sigma^(d + 1) I_ZZ]$ via @p5-kcd-prop-anderson-ucs gives the stated exact sequence.
]

#remark("Non-perturbative 't Hooft anomalies and the Dai--Freed eta-invariant")[
  By the *anomaly inflow* principle, the 't Hooft anomaly of a $d$-dimensional quantum field theory with compact Lie Wick-rotatable symmetry type $H$ is an invertible field theory in spacetime dimension $d + 1$. Under the Freed--Hopkins classification (@p5-kcd-thm-fh, proved in their continuous topological model and conjectured for general invertible QFTs, with the discrete torsion sector governed by Theorem 1.1), this anomaly class lies in $I_ZZ^(d + 2)(M T H)$:
  $
    0 -> op("Hom")(op("Tor")(Omega_(d + 1)^H), op("U")(1)) -> I_ZZ^(d + 2)(M T H) -> op("Hom")(Omega_(d + 2)^H, ZZ) -> 0.
  $
  + The *free quotient* $op("Hom")(Omega_(d + 2)^H, ZZ)$ encodes *perturbative (local / curvature) anomalies*: for complex chiral fermions in even spacetime dimension $d$, it is the degree-$(d + 2)$ anomaly polynomial computed by the Atiyah--Singer index theorem (#part-ref(<p9-ih-sec-index>, [Part IX, Extended Note 7])) via $integral_(Z^(d + 2)) hat(A)(Z) op("ch")(E)$ on closed $(d + 2)$-manifolds.
  + The *torsion subgroup* $op("Hom")(op("Tor")(Omega_(d + 1)^H), op("U")(1))$ encodes *global (non-perturbative) anomalies* invisible to Feynman diagrams and curvature polynomials. For a self-adjoint Dirac operator $D_Y$ (#part-ref(<dg-extD-sec-dirac>, [Part IX, Extended Note 4])) on a closed Riemannian $(d + 1)$-manifold $Y$, let $eta_0(D_Y)$ be the value at $s = 0$ of the *meromorphic continuation* of the Dirichlet series $eta(s; D_Y) := sum_(lambda != 0) op("sgn")(lambda) |lambda|^(-s)$ (convergent for $op("Re")(s) >> 0$ and regular at $s = 0$), and define the *reduced $eta$-invariant* $xi(D_Y) := (eta_0(D_Y) + h) slash 2$ with $h := dim ker D_Y$. Dai and Freed (1994) proved that for a complex chiral fermion the anomaly partition function is the determinant phase $Z_"det"(Y) = exp(plus.minus 2 pi i xi(D_Y))$, while for a real (Majorana) fermion the Pfaffian takes a square root, giving $Z_"Pf"(Y) = exp(plus.minus pi i xi(D_Y)) = exp(plus.minus 2 pi i (xi(D_Y) slash 2))$:
    $
      Z_"det"(Y) = exp(plus.minus 2 pi i xi(D_Y)), quad Z_"Pf"(Y) = exp(plus.minus pi i xi(D_Y)), quad xi(D_Y) := 1 / 2 (eta_0(D_Y) + dim ker D_Y).
    $
    When $Y = partial Z$ bounds a compact $(d + 2)$-manifold $Z$ equipped with a compatible extending spin/twisted structure, a product metric and connection near the boundary $Y$, and Atiyah--Patodi--Singer global boundary conditions, the Atiyah--Patodi--Singer index theorem gives $op("ind")(D_Z) = integral_Z hat(A)(Z) op("ch")(E) - xi(D_Y) in ZZ$, so $exp(-2 pi i xi(D_Y)) = exp(-2 pi i integral_Z hat(A)(Z) op("ch")(E))$. When the local anomaly polynomial vanishes, this phase is a *bordism invariant* defining a homomorphism $Omega_(d + 1)^H -> op("U")(1)$. Key examples distinguish the boundary anomalous dimension from the bulk SPT dimension: Witten's $op("SU")(2)$ anomaly for a $4$D chiral fermion ($5$D bulk, $Omega_5^(op("Spin"))(B op("SU")(2)) = ZZ slash 2$); the Fidkowski--Kitaev collapse of $1 + 1$D ($2$D bulk) class BDI superconductors ($1$D boundary anomaly, $Omega_2^(op("Pin")^-) = ZZ slash 8$); and the $3 + 1$D ($4$D bulk) class DIII topological superconductor ($3$D boundary anomaly, $Omega_4^(op("Pin")^+) = ZZ slash 16$), detected on round $op("Pin")^+$ $RR P^4$ where $eta_0 = plus.minus 1 slash 4$ and $h = 0$ give $xi = plus.minus 1 slash 8$ and Majorana Pfaffian phase $exp(-pi i xi) = exp(plus.minus 2 pi i slash 16)$ (so the $ZZ slash 16$ generator is $xi slash 2 = plus.minus 1 slash 16$, not $xi$).
] <p5-kcd-rem-dai-freed>

== Cheeger--Simons Differential Characters, Deligne Cohomology, and Higher Gauge Fields <p5-kcd-sec-diff-cohom>

Both K-theory and cobordism are homotopy-invariant topological functors: they forget local geometric data such as a connection $A$, its curvature $F = dif A + A and A$, or its holonomy around non-contractible loops. In gauge theory and string theory, however, the physical field *is* a connection on a bundle or higher gerbe. *Differential cohomology* refines integral cohomology $H^k(M; ZZ)$ on smooth manifolds $M$ to a functor $hat(H)^k(M; ZZ)$ that is *not* homotopy-invariant, combining a topological characteristic class in $H^k(M; ZZ)$ with a closed differential form in $Omega^k(M)$ and flat holonomies in $H^(k - 1)(M; RR slash ZZ)$.

#definition("Cheeger--Simons differential characters")[
  Let $M$ be a smooth manifold, let $C_m(M)$ be the group of smooth singular $m$-chains on $M$, and let $Z_m(M) := ker(partial : C_m(M) -> C_(m - 1)(M))$ be the subgroup of smooth $m$-cycles. For an integer $k >= 1$, a *Cheeger--Simons differential character of degree $k$* is a group homomorphism
  $
    chi : Z_(k - 1)(M) -> RR slash ZZ
  $
  for which there exists a smooth differential $k$-form $omega in Omega^k(M)$ satisfying
  $
    chi(partial c) = integral_c omega mod ZZ quad "for every" c in C_k(M).
  $
  The set of all degree-$k$ differential characters on $M$ forms an abelian group $hat(H)^k(M; ZZ)$ under pointwise addition in $RR slash ZZ$. We set $hat(H)^0(M; ZZ) := H^0(M; ZZ)$.
] <p5-kcd-def-cs>

#lemma("Uniqueness, closedness, and integrality of curvature")[
  For every integer $k >= 1$ and every differential character $chi in hat(H)^k(M; ZZ)$, the $k$-form $omega in Omega^k(M)$ satisfying $chi(partial c) = integral_c omega mod ZZ$ is unique, closed ($dif omega = 0$), and has integral periods: $omega in Omega^k_ZZ(M) := {eta in Omega^k(M) : dif eta = 0 "and" integral_z eta in ZZ "for all" z in Z_k(M)}$.
] <p5-kcd-lem-cs-curv>

#proof[
  *Uniqueness:* If $omega_1, omega_2 in Omega^k(M)$ both represent $chi compose partial$, then $eta := omega_1 - omega_2$ satisfies $integral_c eta in ZZ$ for every smooth $k$-chain $c$. Fix a coordinate chart $U subset.eq M$ around any $p in M$ and any $k$-simplex $sigma_t : Delta^k -> U$ shrinking linearly to $p$ with side length $t in [0, 1]$. The function $t |-> integral_(sigma_t) eta$ is continuous, takes values in the discrete group $ZZ$, and vanishes at $t = 0$, hence vanishes identically. Dividing by $t^k$ as $t -> 0^+$ forces $eta_p = 0$ on every $k$-tuple of tangent vectors at $p$, so $omega_1 = omega_2$.

  *Closedness:* For any smooth $(k + 1)$-chain $e in C_(k + 1)(M)$, Stokes' theorem (#part-ref(<dg-ch02-sec-stokes>, [Part IX, Chapter 2])) gives
  $
    integral_e dif omega = integral_(partial e) omega equiv chi(partial^2 e) = chi(0) = 0 mod ZZ.
  $
  By the same shrinking-simplex argument applied to the $(k + 1)$-form $dif omega$, we conclude $dif omega = 0$.

  *Integral periods:* For any smooth $k$-cycle $z in Z_k(M)$, $partial z = 0$, so $integral_z omega equiv chi(partial z) = chi(0) = 0 mod ZZ$, i.e., $integral_z omega in ZZ$. Thus $omega in Omega^k_ZZ(M)$.
]

Writing $R(chi) := omega in Omega^k_ZZ(M)$ for the *curvature map*, we obtain the fundamental structural theorem of differential cohomology: $hat(H)^k(M; ZZ)$ sits at the center of a commutative diagram of four canonical maps and exact sequences called the *differential cohomology diamond*.

#theorem("The differential cohomology diamond")[
  For every smooth manifold $M$ and integer $k >= 1$, there exist natural group homomorphisms:
  + *Curvature* $R : hat(H)^k(M; ZZ) -> Omega^k_ZZ(M)$, $chi |-> omega$;
  + *Characteristic class* $I : hat(H)^k(M; ZZ) -> H^k(M; ZZ)$;
  + *Flat inclusion* $j : H^(k - 1)(M; RR slash ZZ) -> hat(H)^k(M; ZZ)$, viewing a $(k - 1)$-cohomology class as a homomorphism $Z_(k - 1)(M) -> RR slash ZZ$ vanishing on boundaries;
  + *Topological trivialization* $a : Omega^(k - 1)(M) slash Omega^(k - 1)_ZZ(M) -> hat(H)^k(M; ZZ)$, sending $[alpha]$ to $chi_alpha(z) := integral_z alpha mod ZZ$.
  These maps satisfy $R compose a = dif$, $I compose j = -beta_"Bock"$ (the Bockstein homomorphism from $0 -> ZZ -> RR -> RR slash ZZ -> 0$, up to sign convention), and $[R(chi)]_"dR" = r(I(chi))$ in $H^k(M; RR)$ (where $r : H^k(M; ZZ) -> H^k(M; RR)$ is coefficient extension). Furthermore, the following three sequences are exact:
  $
    0 -> H^(k - 1)(M; RR slash ZZ) ->^j hat(H)^k(M; ZZ) ->^R Omega^k_ZZ(M) -> 0,
  $
  $
    0 -> Omega^(k - 1)(M) slash Omega^(k - 1)_ZZ(M) ->^a hat(H)^k(M; ZZ) ->^I H^k(M; ZZ) -> 0,
  $
  $
    0 -> H^(k - 1)(M; RR) slash H^(k - 1)(M; ZZ)_RR -> hat(H)^k(M; ZZ) ->^((I, R)) A^k(M) -> 0,
  $
  where $H^(k - 1)(M; ZZ)_RR := op("im")(r : H^(k - 1)(M; ZZ) -> H^(k - 1)(M; RR))$ and $A^k(M) := {(u, omega) in H^k(M; ZZ) times Omega^k_ZZ(M) : r(u) = [omega]_"dR"}$ is the fiber product over $H^k(M; RR)$.
] <p5-kcd-thm-diamond>

#proof[
  *Construction of $I$:* Since $Z_(k - 1)(M) subset.eq C_(k - 1)(M)$ is a subgroup of a free abelian group, $Z_(k - 1)(M)$ is free, so $chi : Z_(k - 1)(M) -> RR slash ZZ$ lifts along the surjection $RR -> RR slash ZZ$ to a homomorphism $Z_(k - 1)(M) -> RR$, which then extends to $tilde(chi) : C_(k - 1)(M) -> RR$ because $RR$ is divisible (equivalently, $C_(k - 1)(M) slash Z_(k - 1)(M) tilde.equiv B_(k - 2)(M) subset.eq C_(k - 2)(M)$ is free, so $Z_(k - 1)(M)$ is a direct summand of $C_(k - 1)(M)$). Define a real $k$-cochain $c_chi in op("Hom")(C_k(M), RR)$ by
  $
    c_chi(sigma) := integral_sigma omega - tilde(chi)(partial sigma).
  $
  By definition of $omega$, $c_chi(sigma) in ZZ$ for every $sigma in C_k(M)$, so $c_chi in C^k(M; ZZ)$ is an *integral* cochain. Its coboundary is $(delta c_chi)(e) = integral_(partial e) omega - tilde(chi)(partial^2 e) = integral_e dif omega = 0$ by Stokes' theorem and @p5-kcd-lem-cs-curv, so $c_chi$ is an integral $k$-cocycle! Changing the lift $tilde(chi)$ to $tilde(chi) + psi$ changes $tilde(chi)|_(Z_(k - 1))$ by a $ZZ$-valued homomorphism on $Z_(k - 1)(M)$; since $C_(k - 1)(M) slash Z_(k - 1)(M) tilde.equiv B_(k - 2)(M) subset.eq C_(k - 2)(M)$ is free, $psi|_(Z_(k - 1))$ extends to an integral cochain $n in C^(k - 1)(M; ZZ)$, and because $partial sigma in Z_(k - 1)(M)$ we have $psi(partial sigma) = n(partial sigma) = (delta n)(sigma)$, shifting $c_chi$ by $-delta n$. Thus $I(chi) := [c_chi] in H^k(M; ZZ)$ is well-defined. Moreover, in $C^k(M; RR)$, $c_chi = omega - delta tilde(chi)$ differs from the integration cochain of $omega$ by a real coboundary, proving $r(I(chi)) = [omega]_"dR"$ via the de Rham isomorphism (#part-ref(<dg-ch07>, [Part IX, Chapter 7])).

  *Exactness of the curvature sequence:* By definition, $chi in ker(R)$ iff $chi(partial c) = 0$ for all $c in C_k(M)$, i.e., $chi$ descends to a homomorphism $H_(k - 1)(M; ZZ) -> RR slash ZZ$. By the Universal Coefficient Theorem (since $RR slash ZZ$ is divisible, $op("Ext")^1_ZZ(H_(k - 2), RR slash ZZ) = 0$), $op("Hom")(H_(k - 1)(M; ZZ), RR slash ZZ) tilde.equiv H^(k - 1)(M; RR slash ZZ)$, so $j$ is injective with image $ker(R)$. To see $R$ is surjective, let $omega in Omega^k_ZZ(M)$. Its de Rham class $[omega]_"dR" in H^k(M; RR)$ has integral periods, hence lies in the image of $r : H^k(M; ZZ) -> H^k(M; RR)$; pick an integral cocycle $u in Z^k(M; ZZ)$ with $[u]_RR = [omega]_"dR"$. Then $omega - u = delta lambda$ for some real cochain $lambda in C^(k - 1)(M; RR)$. Defining $chi(z) := lambda(z) mod ZZ$ on $z in Z_(k - 1)(M)$ gives $chi(partial c) = (delta lambda)(c) = integral_c omega - u(c) equiv integral_c omega mod ZZ$, so $chi in hat(H)^k(M; ZZ)$ and $R(chi) = omega$.

  *Exactness of the characteristic-class sequence and Bockstein relation:* First check $I compose j = -beta_"Bock"$: if $chi = j([f])$ is a flat character ($omega = 0$) represented by a mod-$ZZ$ cocycle $f in Z^(k - 1)(M; RR slash ZZ)$ with real cochain lift $lambda in C^(k - 1)(M; RR)$, taking $tilde(chi) = lambda$ gives $c_chi(sigma) = 0 - lambda(partial sigma) = -(delta lambda)(sigma)$, whose integral cohomology class is $-beta_"Bock"([f])$. Next, by Stokes' theorem, $chi_alpha(partial c) = integral_(partial c) alpha = integral_c dif alpha mod ZZ$, so $R(a([alpha])) = dif alpha$. Using $tilde(chi)_alpha(c) := integral_c alpha$ as the real lift gives $c_(chi_alpha)(sigma) = integral_sigma dif alpha - integral_(partial sigma) alpha = 0$, hence $I(a([alpha])) = 0$. Moreover, $chi_alpha = 0$ iff $integral_z alpha in ZZ$ for all $z in Z_(k - 1)(M)$, which by the same shrinking-simplex argument forces $dif alpha = 0$ and $alpha in Omega^(k - 1)_ZZ(M)$; thus $a$ is injective. Conversely, if $I(chi) = 0$, then $c_chi = delta n$ for some $n in C^(k - 1)(M; ZZ)$, so the de Rham class $[R(chi)]_"dR" = r(I(chi)) = 0$, giving $R(chi) = dif alpha$ for some $alpha in Omega^(k - 1)(M)$. Then $chi - a([alpha])$ has zero curvature and zero image under $I$, hence comes via $j$ from $ker(beta_"Bock" : H^(k - 1)(M; RR slash ZZ) -> H^k(M; ZZ)) = op("im")(H^(k - 1)(M; RR) -> H^(k - 1)(M; RR slash ZZ))$. Representing that real cohomology class by a closed $(k - 1)$-form $eta$ (by de Rham's theorem) gives $chi = a([alpha + eta])$. Finally, $I$ is surjective because every $u in H^k(M; ZZ)$ has a closed de Rham representative $omega in Omega^k_ZZ(M)$ with $[omega]_"dR" = r(u)$, and the lift construction for $R$ produces $chi$ with $I(chi) = u$ and $R(chi) = omega$ simultaneously. This also proves surjectivity of $(I, R)$ onto $A^k(M)$, while $ker(I, R) = ker(R) inter op("im")(a)$ consists of closed $(k - 1)$-forms modulo $Omega^(k - 1)_ZZ(M)$, which by de Rham's theorem equals $H^(k - 1)(M; RR) slash H^(k - 1)(M; ZZ)_RR$.
]

While Cheeger--Simons characters describe differential cohomology globally through holonomy functionals on cycles, *Deligne cohomology* constructs the exact same groups locally from transition data and differential forms on an open cover---making the identification with connections on bundles and gerbes completely transparent.

#definition("Smooth Deligne cohomology and bundle gerbes")[
  For $k >= 1$, the *smooth Deligne complex* $ZZ(k)_cal(D)$ on a smooth manifold $M$ is the complex of sheaves concentrated in degrees $0, 1, dots, k$:
  $
    ZZ(k)_cal(D) : quad 0 -> underline(ZZ) -> Omega^0 ->^dif Omega^1 ->^dif dots.c ->^dif Omega^(k - 1) -> 0
  $
  where $underline(ZZ)$ is the constant sheaf and $Omega^p$ is the sheaf of smooth *real* $p$-forms (equivalently, via the exponential sheaf sequence $0 -> underline(ZZ) -> Omega^0 ->^(exp(2 pi i -)) cal(C)^infinity(-, op("U")(1)) -> 0$ into the sheaf $cal(C)^infinity(-, op("U")(1))$ of smooth $op("U")(1)$-valued functions, $ZZ(k)_cal(D)$ is quasi-isomorphic to the shifted complex $cal(C)^infinity(-, op("U")(1)) ->^((1 slash (2 pi i)) dif log) Omega^1 ->^dif dots.c ->^dif Omega^(k - 1)$ in degrees $1, dots, k$). Its *Deligne cohomology* is the sheaf hypercohomology $H^k(M; ZZ(k)_cal(D))$, computed on a good open cover $cal(U) = {U_alpha}$ (where all finite intersections are contractible) as the degree-$k$ total cohomology of the #("\u{010C}")ech--de Rham bicomplex (#part-ref(<co4-xb-sec-bicomplex>, [Extended Note 3])):
  + *(Degree $k = 2$: $op("U")(1)$-bundles with connection)* A Deligne $2$-cocycle is a pair $(g_(alpha beta), A_alpha)$ with smooth $g_(alpha beta) : U_(alpha beta) -> op("U")(1)$ and real $A_alpha in Omega^1(U_alpha)$ satisfying $g_(alpha beta) g_(beta gamma) g_(gamma alpha) = 1$ on $U_(alpha beta gamma)$ and $A_beta - A_alpha = (1 slash (2 pi i)) dif log g_(alpha beta)$ on $U_(alpha beta)$.
  + *(Degree $k = 3$: bundle gerbes with connective structure and curving)* A Deligne $3$-cocycle is a triple $(g_(alpha beta gamma), A_(alpha beta), B_alpha)$ with smooth $g_(alpha beta gamma) : U_(alpha beta gamma) -> op("U")(1)$, real $A_(alpha beta) in Omega^1(U_(alpha beta))$, and real $B_alpha in Omega^2(U_alpha)$ satisfying:
    $
      (delta g)_(alpha beta gamma delta) = 1, quad A_(beta gamma) - A_(alpha gamma) + A_(alpha beta) = 1 / (2 pi i) dif log g_(alpha beta gamma), quad B_beta - B_alpha = dif A_(alpha beta).
    $
    Because $dif B_beta - dif B_alpha = dif^2 A_(alpha beta) = 0$, the local $3$-forms $dif B_alpha$ glue into a globally well-defined closed *curvature $3$-form* $H in Omega^3_ZZ(M)$ with $H|_(U_alpha) = dif B_alpha$, whose integral class $[g] in caron(H)^2(M; cal(C)^infinity(-, op("U")(1))) tilde.equiv H^3(M; ZZ)$ is the *Dixmier--Douady class* of the bundle gerbe.
] <p5-kcd-def-deligne>

#proposition("Deligne--Cheeger--Simons isomorphism and higher gauge fields")[
  For every smooth manifold $M$ and $k >= 1$, there is a natural isomorphism $H^k(M; ZZ(k)_cal(D)) tilde.equiv hat(H)^k(M; ZZ)$, compatible with the differential cohomology diamond (@p5-kcd-thm-diamond) and with a graded-commutative ring product $* : hat(H)^k(M; ZZ) times hat(H)^ell(M; ZZ) -> hat(H)^(k + ell)(M; ZZ)$ lifting both the cup product on $H^*(M; ZZ)$ and the wedge product on $Omega^*_ZZ(M)$ (satisfying $R(chi_1 * chi_2) = R(chi_1) and R(chi_2)$ and $I(chi_1 * chi_2) = I(chi_1) smile I(chi_2)$). In low degrees, this yields a unified geometric dictionary for gauge fields and topological actions:
  + *($k = 1$)* $hat(H)^1(M; ZZ) tilde.equiv C^infinity(M, op("U")(1))$ (smooth circle-valued Higgs / phase fields).
  + *($k = 2$: Maxwell theory and Dirac quantization)* $hat(H)^2(M; ZZ)$ classifies principal $op("U")(1)$-bundles with connection $(P, nabla)$ up to gauge equivalence. Writing $A_alpha^nabla in i Omega^1(U_alpha)$ for the $frak(u)(1)$-valued local connection $1$-form with curvature $F_nabla = dif A_alpha^nabla in i Omega^2(M)$, the real Deligne $1$-form $A_alpha := (i slash (2 pi)) A_alpha^nabla in Omega^1(U_alpha)$ satisfies $dif A_alpha = (i slash (2 pi)) F_nabla = R(chi) in Omega^2_ZZ(M)$ (enforcing Dirac magnetic flux quantization $integral_(S^2) F_nabla in 2 pi i ZZ$), parallel transport gives $op("hol")_nabla(gamma) = exp(-integral_gamma A^nabla) = exp(2 pi i chi(gamma))$ with Wilson loop character $chi(gamma) = (1 slash (2 pi i)) log op("hol")_nabla(gamma)$, and $I(chi) = c_1(P) in H^2(M; ZZ)$.
  + *($k = 3$: string $B$-field and Wess--Zumino terms)* $hat(H)^3(M; ZZ)$ classifies Kalb--Ramond $B$-fields (bundle gerbes with connection and curving) with $3$-form curvature $H in Omega^3_ZZ(M)$ (given locally by $H|_(U_alpha) = dif B_alpha$, and globally as $H = dif B$ only when $H$ is exact) and worldsheet surface holonomy $exp(2 pi i chi(Sigma))$ around closed oriented $2$-cycles $Sigma$. For a $2$D sigma model with target a compact simple simply connected Lie group $G$, the level-$k$ *Wess--Zumino amplitude* of a map $phi : Sigma -> G$ is $exp(2 pi i chi_"WZ"(phi_*[Sigma]))$, where $chi_"WZ" in hat(H)^3(G; ZZ)$ has curvature $H = k dot.c omega_3$ ($omega_3$ the bi-invariant Cartan $3$-form normalized so that $integral_z omega_3 = 1$ on a generator $z$ of $H_3(G; ZZ) tilde.equiv ZZ$, which for $G = op("SU")(2) tilde.equiv S^3$ is $integral_(op("SU")(2)) omega_3 = 1$).
  + *($k = 4$: $3$D Chern--Simons theory)* For a principal $G$-bundle with connection $(P, A)$ on a manifold $M$ and an integral degree-$4$ characteristic class represented in Chern--Weil theory by an invariant quadratic polynomial $P(F_A)$ on $frak(g)$ (for example, $c_2$ for $G = op("SU")(N)$ in the defining representation, where $P(F_A) = (1 slash (8 pi^2)) op("tr")(F_A and F_A)$), Cheeger--Simons theory lifts $(P, A)$ canonically to a differential character $hat(c)(P, A) in hat(H)^4(M; ZZ)$ with curvature $R(hat(c)) = P(F_A)$. Evaluating $hat(c)(P, A)$ on the fundamental cycle $[M^3]$ of a closed oriented $3$-manifold produces the gauge-invariant Chern--Simons exponential $exp(2 pi i op("CS")(A)) = exp(2 pi i hat(c)(P, A)([M^3])) in op("U")(1)$ without requiring a global trivialization of $P$.
] <p5-kcd-prop-deligne-cs>

#proof-sketch[
  To map a Deligne $k$-cocycle on a good cover $cal(U)$ to a differential character $chi : Z_(k - 1)(M) -> RR slash ZZ$, subdivide any smooth $(k - 1)$-cycle $z$ finely enough that every simplex lies in an open set $U_alpha$, and pair the components of the #("\u{010C}")ech--de Rham cocycle against the simplices and their faces (for $k = 2$, using the real normalized connection $1$-form $A_alpha = (i slash (2 pi)) A_alpha^nabla$, summing $+integral_(gamma_alpha) A_alpha$ along edges plus $(1 slash (2 pi i)) log g_(alpha beta)$ at vertices yields $(1 slash (2 pi i)) log op("hol")_nabla(gamma) mod ZZ$; for $k = 3$, summing $+integral_(Sigma_alpha) B_alpha$ over faces, $+integral_(e_(alpha beta)) A_(alpha beta)$ over edges, and $(1 slash (2 pi i)) log g_(alpha beta gamma)$ at triple vertices yields the surface holonomy). Stokes' theorem on the subdivided chains verifies that $chi(partial c) = integral_c omega mod ZZ$, and the five lemma applied to the matching short exact sequences of the hypercohomology spectral sequence and @p5-kcd-thm-diamond proves that the resulting homomorphism $H^k(M; ZZ(k)_cal(D)) -> hat(H)^k(M; ZZ)$ is an isomorphism. For the Wess--Zumino term, whenever $phi_*[Sigma] = partial B^3$ bounds a $3$-chain $B^3$ in $G$, the defining Cheeger--Simons equation yields $chi_"WZ"(phi_*[Sigma]) = integral_(B^3) H mod ZZ$; changing $B^3$ to $B'^3$ shifts the integral by $integral_(B^3 - B'^3) H in ZZ$ precisely because $H in Omega^3_ZZ(G)$ has integral periods ($k in ZZ$), guaranteeing well-definedness of $exp(2 pi i chi_"WZ"(phi_*[Sigma]))$. Uniqueness of ordinary differential cohomology (Simons--Sullivan 2008) shows that any contravariant functor on smooth manifolds carrying the compatible diamond structure maps $(R, I, j, a)$ (or minimally $(R, j, a)$ compatible with $S^1$-integration) is canonically isomorphic to $hat(H)^*(-; ZZ)$.
]

#key-idea[
  *A unified hierarchy of generalized and differential cohomology.* Topological K-theory, cobordism, and ordinary cohomology are all generalized cohomology theories represented by spectra ($K U$, $K O$, $M T H$, $H ZZ$). Anderson duality ($I_ZZ$) turns geometric bordism spectra $M T H$ into the classifying cohomology theory for reflection-positive invertible phases and anomalies. Finally, Hopkins--Singer differential generalized cohomology refines a spectrum $E$ equipped with differential data $(E, A, c)$ (a spectrum $E$, a graded real cochain complex $A$ representing $E^*(op("pt")) times.o RR$, and a rationalization map $c : E -> H A$) into a differential cohomology functor $hat(E)^*(M)$ on smooth manifolds $M$---such as differential K-theory $hat(K)^*(M)$ and differential cobordism / differential Anderson-dual theories on smooth manifolds---combining topological homotopy invariants with local differential-geometric fields and secondary invariants such as Chern--Simons forms and $eta$-invariants.
] <p5-kcd-key-unification>

#reference-note[
  Standard references for topological K-theory and Bott periodicity are M. F. Atiyah, *K-Theory* (1967), M. Karoubi, *K-Theory: An Introduction* (1978), and A. Hatcher, *Vector Bundles and K-Theory*; for the ten-fold way and D-branes, see A. Kitaev, *Periodic table for topological insulators and superconductors* (2009), D. S. Freed and G. W. Moore, *Twisted equivariant matter* (2013), and E. Witten, *D-branes and K-theory* (1998). For Thom spectra, Spin/Pin cobordism, Anderson duality, and anomalies, see R. E. Stong, *Notes on Cobordism Theory* (1968), R. C. Kirby and L. R. Taylor, *Pin structures on low-dimensional manifolds* (1990), X. Dai and D. S. Freed, *$eta$-invariants and determinant lines* (1994), and D. S. Freed and M. J. Hopkins, *Reflection positivity and invertible topological phases*, Geom. Topol. 25 (2021). For differential cohomology and bundle gerbes, see J. Cheeger and J. Simons, *Differential characters and geometric invariants* (1985), J.-L. Brylinski, *Loop Spaces, Characteristic Classes and Geometric Quantization* (1993), M. K. Murray, *Bundle gerbes* (1996), M. J. Hopkins and I. M. Singer, *Quadratic functions in geometry, topology, and M-theory* (2005), and J. Simons and D. Sullivan, *Axiomatic characterization of ordinary differential cohomology* (2008).
] <p5-kcd-ref-sources>

== Exercises <p5-kcd-sec-exercises>

#exercise([Stable triviality and Chern character on $S^2$])[
  + Show that the tangent bundle $T S^2$ of the $2$-sphere is nontrivial as a real vector bundle (e.g., via its Euler class or the hairy-ball theorem), yet satisfies $T S^2 plus.o underline(RR) tilde.equiv underline(RR)^3$, and deduce that $[T S^2] = 2 [underline(RR)]$ in $K O(S^2)$.
  + Identify $S^2 = CC P^1$ and let $H -> CC P^1$ be the hyperplane line bundle (dual to the tautological bundle). Using the Euler sequence $0 -> underline(CC) -> H^(plus.o 2) -> T CC P^1 -> 0$ of complex vector bundles, express $[T CC P^1]$ in terms of $[underline(CC)]$ and the Bott generator $beta = [H] - [underline(CC)] in tilde(K)(S^2)$, and verify that $op("ch")(T CC P^1) = 1 + 2 c_1(H) in H^"even"(S^2; QQ)$.
] <p5-kcd-exer-s2-ktheory>

#exercise([Orientation, Spin, and Pin structures on $RR P^n$])[
  Using the total Stiefel--Whitney class $w(T RR P^n) = (1 + a)^(n + 1) in H^*(RR P^n; ZZ slash 2) tilde.equiv (ZZ slash 2)[a] slash (a^(n + 1))$ together with @p5-kcd-lem-pin-sw:
  + Compute $w_1(T RR P^n)$ and $w_2(T RR P^n)$ as functions of $n mod 4$.
  + Classify all integers $n >= 1$ for which $RR P^n$ admits (i) an orientation ($op("SO")$), (ii) a $op("Spin")$-structure, (iii) a $op("Pin")^+$-structure, and (iv) a $op("Pin")^-$-structure.
] <p5-kcd-exer-rpn-pin>

#exercise([Computing invertible phases via Anderson duality])[
  Using @p5-kcd-prop-anderson-ucs and the low-dimensional bordism table in #note-ref(<p5-kcd-sec-cobordism>, [the cobordism section]):
  + Compute the full Anderson-dual groups $op("TP")_d(op("Spin")) = I_ZZ^(d + 1)(M T op("Spin"))$ for $d = 1, 2, 3$ (obtaining $ZZ slash 2$, $ZZ slash 2$, and $ZZ$), and distinguish the discrete torsion (SPT) subgroup (which vanishes at $d = 3$) from the free quotient (Chern--Simons / chiral central charge) in each dimension.
  + Compute $op("TP")_2(op("Pin")^-)$ directly from the table, and---using the additional fact $Omega_5^(op("Pin")^+) = 0$ (so $op("Hom")(Omega_5^(op("Pin")^+), ZZ) = 0$)---compute $op("TP")_4(op("Pin")^+)$. Explain how these yield the interacting classifications of $1 + 1$D ($2$D bulk) class BDI and $3 + 1$D ($4$D bulk) class DIII topological superconductors.
] <p5-kcd-exer-anderson-phases>

#exercise([Differential characters on $S^2$ and the Dirac monopole])[
  Evaluate the exact sequences of the differential cohomology diamond (@p5-kcd-thm-diamond) on $M = S^2$ in degree $k = 2$:
  + Show that $H^1(S^2; RR slash ZZ) = 0$, and deduce that every principal $op("U")(1)$-bundle with connection on $S^2$ is determined up to gauge equivalence *uniquely* by its curvature $2$-form $R(chi) in Omega^2_ZZ(S^2)$.
  + Let $omega = (1 slash (4 pi)) op("vol")_(S^2)$ be the normalized area form on the unit sphere $S^2$ with $integral_(S^2) omega = 1$. Show that the unique $chi in hat(H)^2(S^2; ZZ)$ with $R(chi) = omega$ represents the Dirac monopole connection on the positive Hopf bundle (dual tautological / hyperplane bundle $H = cal(O)(1)$ over $CC P^1 = S^2$, with first Chern class $I(chi) = +1 in H^2(S^2; ZZ) tilde.equiv ZZ$). Orienting the latitude circle $gamma_theta$ at polar angle $theta in (0, pi)$ as the boundary of the northern spherical cap $D_+(theta)$, show that its holonomy is $exp(2 pi i chi(gamma_theta)) = exp(pi i (1 - cos theta))$.
] <p5-kcd-exer-dirac-monopole>

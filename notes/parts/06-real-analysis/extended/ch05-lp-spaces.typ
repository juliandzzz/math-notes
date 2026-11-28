#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, proof, proof-sketch, reference-note, solution, lean-source
#import "/notes/parts/06-real-analysis/lib.typ": reading-guide
#import "/notes/common/tables.typ": comparison-table
#import "/notes/common/lean.typ": lean-snippet

= $L^p$ Spaces, Measure Theory and Weak Topologies <p5-note-lp>

#part-ref(<co4-unit-functional>, [Part VI's functional-analysis chapter]) establishes Banach-space theory abstractly, and Core Chapters 5--7 and 9 construct measure spaces, Lebesgue integration, and $L^p$. Building on those foundations, Riesz representation identifies $(L^p)^*$ with $L^q$ for $1 < p < infinity$ and (assuming $sigma$-finiteness) for $p = 1$. At $p = infinity$, the dual can be strictly larger than $L^1$. Banach--Alaoglu gives weak-\* compactness of dual unit balls and, by reflexivity, weak compactness of the $L^p$ unit ball for $1 < p < infinity$.
== Reading Guide <co4-xd-sec-guide>
#reading-guide((
  ([Core measure and integration foundations], [18.102 #("\u{00A7}")#("\u{00A7}")3.5--3.6], [Core Chapters 5--7], [@ra-u05-sec-sigma; @ra-u06-sec-mct]),
  ([Core $L^p$ construction and completeness], [18.102 #("\u{00A7}")3.7], [Core Chapter 9], [@ra-u07-sec-lp]),
  ([Duality of $L^p$], [18.102 #("\u{00A7}")4.3 (Thm. 4.16)], [---], [@co4-xd-sec-duality]),
  ([Weak topologies and Banach-Alaoglu], [18.102 #("\u{00A7}")4.1--4.2], [---], [@co4-xd-sec-weak]),
))
#remark("Core foundations already established")[
  Core Chapters 5--7 and 9 establish measure spaces and measurable functions (@ra-u05-sec-sigma, @ra-u05-def-measure, @ra-u05-def-measurable), the Lebesgue integral with monotone and dominated convergence (@ra-u06-sec-mct, @ra-u06-thm-mct, @ra-u06-sec-dct, @ra-u06-thm-dct), and $L^p$ spaces with Young, H#("\u{00F6}")lder, Minkowski, and Riesz--Fischer (@ra-u07-sec-lp, @ra-u07-def-lp, @ra-u07-thm-young, @ra-u07-thm-holder, @ra-u07-thm-minkowski, @ra-u07-thm-riesz-fischer). The duality and weak-topology results below presuppose these foundations.
]
== Duality of $L^p$ <co4-xd-sec-duality>
For conjugate $p, q$ with $p < infinity$, H#("\u{00F6}")lder shows that $g in L^q$ defines a bounded
functional $f |-> integral f g dif mu$ on $L^p$ of norm at most $norm(g)_q$; Riesz
representation shows that this map is an isometric isomorphism for $1 < p < infinity$, and
also for $p = 1$ when $mu$ is $sigma$-finite.
#theorem("Riesz representation for Lp spaces")[
  Let $(Omega, Sigma, mu)$ be a measure space and $q$ conjugate to $p$. (i) If
  $1 < p < infinity$, then $Phi : L^q -> (L^p)^*$,
  $
    g |-> (f |-> integral f g dif mu),
  $
  is an
  isometric isomorphism. (ii) If $p = 1$ and $mu$ is $sigma$-finite, then
  $Phi : L^infinity -> (L^1)^*$ is an isometric isomorphism.
] <co4-xd-thm-lp-dual>
#reference-note[
  18.102, Theorem 4.16 proves both parts: for $1 < p < infinity$ and nonzero $g in L^q$ (writing $op("sgn")(z) = z slash abs(z)$ for $z != 0$ and $op("sgn")(0) = 0$) the isometry is obtained by
  testing against the normalized function $f = norm(g)_q^(1-q) abs(g)^(q-1) overline(op("sgn")(g))$ (which satisfies $norm(f)_p = 1$ and $f g = norm(g)_q^(1-q) abs(g)^q >= 0$ in both the real and complex cases, yielding $integral f g dif mu = norm(g)_q$), and surjectivity by minimizing over the unit
  sphere with uniform convexity of $L^p$. For $p = 1$, $sigma$-finiteness supplies a finite-measure set on which
  $abs(g)$ nearly attains $norm(g)_infinity$. A Radon--Nikodym proof of surjectivity also uses $sigma$-finiteness to
  patch the densities constructed on finite-measure pieces.
]
Unlike the finite-$p$ case, there is no general identification of $(L^infinity)^*$ with $L^1$: the dual can be strictly larger, as the counting-measure example below shows.
#proposition("Failure of duality at infinity")[
  On $Omega = NN$ with counting measure, so that $L^1 = ell^1$ and $L^infinity = ell^infinity$,
  the natural map $ell^1 -> (ell^infinity)^*$ is not surjective.
] <co4-xd-prop-dual-fails>
#proof[
  The limit functional on the closed subspace $c subset.eq ell^infinity$ has norm $1$, so
  Hahn-Banach (Chapter 8) extends it to $Lambda in (ell^infinity)^*$. If

  $
    Lambda(x) = sum_n a_n x_n
  $
   with $a in ell^1$, then for $u_N = (1, dots, 1, 0, dots)$ with $N$
  ones, $u_N in c_0$ and $lim u_N = 0$, so
  $
    sum_(n <= N) a_n = 0
  $
   for all $N$ and $a = 0$. But
  $bold(1) in c$ has $lim bold(1) = 1$, so
  $
    1 = Lambda(bold(1)) = sum_n a_n = 0,
  $
  a contradiction.
] <co4-xd-proof-dual-fails>
#corollary("Reflexivity of the Lp spaces")[
  For $1 < p < infinity$ and any measure space, $L^p$ is reflexive.
] <co4-xd-cor-reflexive>
#proof[
  Let $Phi:L^q -> (L^p)^*$ and $Psi:L^p -> (L^q)^*$ be the two integral isomorphisms, and let
  $J:L^p -> (L^p)^(**)$ be the canonical embedding. For $f in L^p$ and $g in L^q$,
  $ (Phi^* J(f))(g) = J(f)(Phi(g)) = integral f g dif mu = Psi(f)(g). $
  Therefore $J = (Phi^*)^(-1) compose Psi$ is surjective; it is an isometry by Hahn--Banach.
]
== Weak Topologies and Banach-Alaoglu <co4-xd-sec-weak>
#definition("Weak and weak-* topologies")[
  Let $X$ be a normed space with dual $X^*$. The _weak topology_ $sigma(X, X^*)$ is the initial
  topology for the maps $x |-> f(x)$, $f in X^*$, equivalently the locally convex topology of
  the seminorms $p_f (x) = abs(f(x))$. The _weak-\* topology_ $sigma(X^*, X)$ on $X^*$ is the
  initial topology for the evaluations $f |-> f(x)$, $x in X$. Both are coarser than the norm
  topology, and $sigma(X^*, X)$ is coarser than $sigma(X^*, X^(**))$; they agree exactly when
  $X$ is reflexive.
] <co4-xd-def-weak-topologies>
#proposition("Convergence in the weak topologies")[
  $x_n -> x$ weakly if and only if $f(x_n) -> f(x)$ for all $f in X^*$; and $f_n -> f$ weak-\* if
  and only if $f_n (x) -> f(x)$ for all $x in X$.
] <co4-xd-prop-weak-convergence>
#proof[
  Convergence in an initial topology is convergence in every inducing space; the inducing maps
  are the functionals, respectively the evaluations, and the basic neighborhoods are finite
  intersections of sets ${ y : abs(f(y) - f(x)) < epsilon }$.
]
#theorem("Banach-Alaoglu")[
  For a normed space $X$, the closed unit ball
  $overline(B)_(X^*) = { f in X^* : norm(f) <= 1 }$ is weak-\* compact.
] <co4-xd-thm-banach-alaoglu>
#proof-sketch[
  With $K_x = { lambda in KK : abs(lambda) <= norm(x) }$, Tychonoff's theorem (18.102, Theorem
  1.22) makes $K = product_(x in X) K_x$ compact. The injection $f |-> (f(x))_x$ identifies
  $overline(B)_(X^*)$ with the closed subset of $K$ defined by the linearity equations
  $f(x + lambda y) = f(x) + lambda f(y)$, and the subspace topology is the weak-\* topology
  because both are initial topologies for the same evaluations. The omitted step is Tychonoff's
  theorem; because the closed unit ball is never norm-compact in infinite dimension, passing to
  the coarser weak-\* topology is what makes compactness available.
]
#proposition("The norm is weakly lower semicontinuous")[
  If $x_n -> x$ weakly, the lower-semicontinuity inequality is
  $
    norm(x) <= liminf_n norm(x_n).
  $
  If $x = 0$, the inequality is immediate. Otherwise, Hahn-Banach (Chapter 8) supplies
  $f in X^*$ with $norm(f) = 1$ and $f(x) = norm(x)$. Since the norm is continuous and
  $x_n -> x$ weakly, $norm(f(x_n)) -> norm(x)$; moreover,
  $norm(f(x_n)) <= norm(x_n)$ for every $n$. Hence
  $norm(x) = lim_n norm(f(x_n)) <= liminf_n norm(x_n)$.
  Hahn-Banach also separates distinct vectors, so a weak limit is unique.
] <co4-xd-prop-norm-lsc>
#example("Weak convergence without norm convergence")[
  In $ell^2$, $e_n -> 0$ weakly because $lr(chevron.l  e_n, y  chevron.r) = overline(y_n) -> 0$ for every $y$, while
  $norm(e_n)_2 = 1$; the inequality is strict, so weak convergence is genuinely weaker than norm
  convergence.
] <co4-xd-ex-weak-convergence>

For $1 < p < infinity$, $L^p$ is reflexive, so the weak topology on $L^p$ coincides with the weak-\*
topology on $(L^p)^(**)$ and Banach--Alaoglu makes its closed unit ball weakly compact (Kakutani's
theorem, the converse characterizing reflexivity by weak compactness of the closed unit ball, is
not proved in 18.102). Whereas #part-ref(<co4-unit-functional>, [Part VI's functional-analysis chapter]) uses Baire category in the norm topology for uniform boundedness, open mapping, and closed graph---without unit-ball compactness in infinite dimension---weak compactness follows here from reflexivity together with Banach--Alaoglu.

#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Categorical, Tropical, and Symplectic Perspectives on Optimization and Control <p14-note-cat-geom-opt>

The eight Core chapters of Part XIV progress through three seemingly distinct domains: convex duality and KKT conditions (@oc-unit-duality-kkt), Bellman dynamic programming (@oc-unit-dynamic-programming), and Pontryagin's maximum principle together with Hamilton--Jacobi--Bellman equations (@oc-unit-pontryagin-hjb). Each of these three pillars is a concrete shadow of a broader structural language developed earlier in this book: convex conjugation is an *antitone Galois connection* (#part-ref(<extF-order-theory>, [Part II Extended Note 6])), dynamic programming is *linear algebra over the tropical (min-plus) semiring*, and continuous-time optimal control is *Hamiltonian symplectic geometry on the cotangent bundle $T^* M$* (#note-ref(<dg-extE>, [Part IX Extended Note 5])).

== Convex Conjugation as an Antitone Galois Connection <p14-cgo-sec-galois>

#definition("Legendre\u{2013}Fenchel conjugate")[
  Let $X$ and $Y$ be real vector spaces in duality via a bilinear pairing $lr(chevron.l dot, dot chevron.r) : X times Y -> RR$ (for instance $X = Y = RR^n$ with the dot product). For any extended-real function $f : X -> [-infinity, +infinity]$, its *Legendre--Fenchel conjugate* $f^* : Y -> [-infinity, +infinity]$ is
  $
    f^*(y) := sup_(x in X) (lr(chevron.l x, y chevron.r) - f(x)),
  $
  and similarly $g^*(x) := sup_(y in Y) (lr(chevron.l x, y chevron.r) - g(y))$ for $g : Y -> [-infinity, +infinity]$.
] <p14-cgo-def-fenchel>

#theorem("Legendre\u{2013}Fenchel conjugation is an antitone Galois connection")[
  Equip the function lattices $overline(RR)^X$ and $overline(RR)^Y$ with the pointwise order ($f_1 <= f_2$ iff $f_1 (x) <= f_2 (x)$ for all $x$). Then the pair of maps $f |-> f^*$ and $g |-> g^*$ forms an *antitone Galois connection* (#part-ref(<extF-order-theory>, [Part II Extended Note 6])): for all $f in overline(RR)^X$ and $g in overline(RR)^Y$,
  $
    f^* <= g <==> g^* <= f <==> forall x in X, forall y in Y, lr(chevron.l x, y chevron.r) - f(x) <= g(y).
  $
] <p14-cgo-thm-galois>

#proof[
  By the definition of supremum, $f^*(y) <= g(y)$ for all $y$ iff $lr(chevron.l x, y chevron.r) - f(x) <= g(y)$
  for all $x, y$. Subtraction from the finite pairing reverses the extended-real order and is an involution, so
  this is equivalent to $lr(chevron.l x, y chevron.r) - g(y) <= f(x)$ for all $x, y$, hence to $g^* <= f$.
  This form does not require adding opposite infinities.
] <p14-cgo-proof-galois>

#corollary("Fenchel\u{2013}Young, biconjugate closure, and weak duality")[
  Immediate formal consequences of the Galois connection $f^* <= g <==> g^* <= f$ (@p14-cgo-thm-galois) include:
  + *(Fenchel--Young inequality)* Taking $g = f^*$ gives $lr(chevron.l x, y chevron.r) - f(x) <= f^*(y)$.
    If $f$ is proper (never $-infinity$ and finite somewhere), this reads $f(x) + f^*(y) >= lr(chevron.l x, y chevron.r)$.
  + *(Order-reversal and biconjugate closure)* $f_1 <= f_2 ==> f_2^* <= f_1^*$, $f^(**) <= f$, and $f^(***) = f^*$;
  + *(Fenchel weak duality)* For proper functions $f, g$ and a linear map $A : X -> Z$ with adjoint $A^* : Z^* -> X^*$,
    $
      inf_(x in X) (f(x) + g(A x)) >= sup_(z^* in Z^*) (-f^*(-A^* z^*) - g^*(z^*)).
    $
  The analytic input---the *Fenchel--Moreau theorem*---identifies the fixed points of biconjugation
  ($f^(**) = f$) as precisely the proper convex functions lower semicontinuous in the weak topology $sigma(X, Y)$
  of the separating dual pair, together with the two constant functions $plus.minus infinity$. The proof uses
  Hahn--Banach separation (#part-ref(<co4-unit-functional>, [Part VI Chapter 8])).
] <p14-cgo-cor-biconjugate>

== Dynamic Programming as Tropical (Min-Plus) Linear Algebra <p14-cgo-sec-tropical>

#definition("The tropical (min-plus) semiring and tropical matrix multiplication")[
  The *tropical semiring* $TT_"min" := (RR union {+infinity}, plus.o, times.o)$ has tropical addition $a plus.o b := min(a, b)$ (additive identity $bold(0)_TT = +infinity$) and tropical multiplication $a times.o b := a + b$ (multiplicative identity $bold(1)_TT = 0$). It satisfies all commutative semiring axioms: $(TT_"min", plus.o, +infinity)$ is an idempotent commutative monoid, $(TT_"min", times.o, 0)$ is a commutative monoid, $+infinity times.o a = +infinity$, and $a times.o (b plus.o c) = (a times.o b) plus.o (a times.o c)$ (since $a + min(b, c) = min(a + b, a + c)$).
  For matrices $A in TT_"min"^(m times n)$ and $B in TT_"min"^(n times p)$, *tropical matrix multiplication* is
  $
    (A times.o B)_(i j) := plus.o.big_(k=1)^n (A_(i k) times.o B_(k j)) = min_(1 <= k <= n) (A_(i k) + B_(k j)).
  $
] <p14-cgo-def-tropical>

#theorem("Bellman dynamic programming as tropical linear algebra")[
  Let $G = (V, E)$ be a finite directed graph ($V = {1, dots, n}$) with edge costs $c_(i j) in RR union {+infinity}$ ($c_(i j) = +infinity$ if $(i, j) in.not E$), assembled into the cost matrix $C in TT_"min"^(n times n)$.
  + The $k$-step minimum-cost matrix $C^(times.o k)$ has $(i, j)$-entry equal to the minimum total cost of a $k$-edge walk from $i$ to $j$.
  + Finite-horizon Bellman backward induction (@oc-unit-dynamic-programming) $V_(t-1)(i) = min_j (c_(i j) + V_t (j))$ is identically the tropical matrix-vector product $V_(t-1) = C times.o V_t$, so $V_0 = C^(times.o T) times.o V_T$.
  + If $G$ has no negative-cost cycles, the all-pairs shortest-path matrix $D$ satisfies the *tropical linear fixed-point equation* $D = I_TT plus.o (C times.o D)$ and is given by the finite tropical Kleene star $D = I_TT plus.o C plus.o C^(times.o 2) plus.o dots plus.o C^(times.o (n-1))$.
] <p14-cgo-thm-bellman-tropical>

#proof[
  By induction on $k$: $(C^(times.o 1))_(i j) = c_(i j)$ is the minimum 1-edge cost, and $(C^(times.o (k+1)))_(i j) = min_r (c_(i r) + (C^(times.o k))_(r j))$ splits every $(k+1)$-edge walk at its first edge $(i, r)$, proving (1). Part (2) is the definition of tropical matrix-vector multiplication, and associativity of tropical matrix multiplication immediately yields $V_0 = C^(times.o T) times.o V_T$. For (3), without negative cycles, every shortest walk can be pruned of cycles to length $< n$, so $D = plus.o.big_(k=0)^(n-1) C^(times.o k)$, and $I_TT plus.o (C times.o D) = I_TT plus.o C plus.o dots plus.o C^(times.o n) = D$ because every $n$-edge walk contains a cycle of nonnegative weight, hence $C^(times.o n) >= D$ pointwise.
] <p14-cgo-proof-bellman-tropical>

== Pontryagin's Maximum Principle and HJB as Symplectic Geometry <p14-cgo-sec-symplectic>

#proposition("Hamiltonian flow on the cotangent bundle and Lagrangian submanifolds")[
  Consider the deterministic optimal control problem (@oc-unit-pontryagin-hjb) of minimizing $integral_0^T L(x, u) dif t + g(x(T))$ subject to $dot(x) = f(x, u)$ on a smooth state manifold $M$. Form the *control Hamiltonian* $cal(H)(x, p, u) := lr(chevron.l p, f(x, u) chevron.r) - L(x, u)$ on $T^* M times U$, and let $H(x, p) := sup_(u in U) cal(H)(x, p, u)$ (assuming the supremum is attained smoothly). Equip $T^* M$ with its canonical symplectic 2-form $omega = sum_i dif x^i and dif p_i$ (#note-ref(<dg-extE>, [Part IX Extended Note 5])). Then:
  + Pontryagin's state--costate equations $dot(x)^i = partial H slash partial p_i$, $dot(p)_i = -partial H slash partial x^i$ are precisely the *Hamiltonian vector field* $iota_(X_H) omega = dif H$, so the optimal state--costate flow preserves the symplectic form $omega$ and conserves $H$ along autonomous extremals ($dif / (dif t) H(x(t), p(t)) = 0$);
   + For smooth $V(t, x)$, the graph $Lambda_t = {(x, -dif_x V(t, x)) : x in M} subset.eq T^* M$ is Lagrangian
     ($omega|_(Lambda_t) = 0$). The Hamiltonian state--costate equations for $p = -dif_x V$ say that this graph
     is transported by the local Hamiltonian flow precisely when
     $dif_x (-partial_t V + H(x, -dif_x V)) = 0$. Thus the HJB equation $-partial_t V + H(x, -dif_x V) = 0$
     implies graph transport; conversely, one must fix the additive function of time, on each connected component,
     to set the spatially constant residual to zero.
] <p14-cgo-prop-symplectic-pmp>

#data-table(
  (
    ([Lagrangian & LP duality (@oc-unit-duality-kkt)], [Antitone Galois connection $f^* <= g <==> g^* <= f$ on $overline(RR)^X$]),
    ([Bellman DP & shortest paths (@oc-unit-dynamic-programming)], [Linear algebra & Kleene star over the tropical semiring $(RR union {+infinity}, min, +)$]),
    ([Pontryagin MP & HJB (@oc-unit-pontryagin-hjb)], [Hamiltonian flow on $(T^* M, omega)$ and Lagrangian submanifolds $p = -dif_x V$]),
  ),
  columns: (1.55fr, 2.35fr),
  header: ([Core optimization/control topic], [Higher-order structural interpretation]),
  size: 9pt,
  inset: 4.5pt,
)

#reference-note[
  See R. T. Rockafellar, *Convex Analysis* (1970); G. Litvinov, "Maslov dequantization, idempotent and tropical mathematics," *J. Math. Sci.* 140 (2007); and A. Agrachev & Y. Sachkov, *Control Theory from the Geometric Viewpoint* (2004). The Lean 4 companion module `Optimization.CategoricalGeometricOptimization` formalizes #ref(<p14-cgo-def-fenchel>)--@p14-cgo-thm-bellman-tropical and energy conservation in @p14-cgo-prop-symplectic-pmp.
]

== Exercises <p14-cgo-sec-exercises>

#exercise("Conjugate of a quadratic and the indicator of a convex cone")[
  Compute $f^*$ for $f(x) = 1/2 norm(x)_2^2$ on $RR^n$ and for the indicator function $iota_K (x) = 0$ ($x in K$), $+infinity$ ($x in.not K$) of a cone $K subset.eq RR^n$, showing that $(iota_K)^* = iota_(K^circle.small)$ is the indicator of the polar cone.
] <p14-cgo-exer-cone>

#exercise("Tropical semiring distributivity and associativity")[
  Verify directly that tropical matrix multiplication $(A times.o B)_(i j) = min_k (A_(i k) + B_(k j))$ is associative and that the identity matrix $I_TT$ ($0$ on the diagonal, $+infinity$ off the diagonal) satisfies $I_TT times.o A = A times.o I_TT = A$.
] <p14-cgo-exer-tropical>

#exercise("Conservation of the Hamiltonian along Pontryagin extremals")[
  Verify by the chain rule that along any smooth solution of $dot(x) = nabla_p H(x, p)$, $dot(p) = -nabla_x H(x, p)$, the quantity $H(x(t), p(t))$ is constant in time.
] <p14-cgo-exer-ham>

#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Elliptic Complexes, Hodge Theory, Atiyah--Singer Index, Yang--Mills, and Wigner's Classification <p9-note-index-hodge-ym>

The preceding Extended Notes of Part IX built K#("\u{00E4}")hler structures, spinor bundles and the Dirac operator, principal bundles and characteristic classes, and compact Lie representations. Four culminating pillars connect that geometric toolkit directly to high-energy theoretical physics and string theory: *Hodge theory* (and Calabi--Yau geometry), the *Atiyah--Singer index theorem* (governing chiral anomalies), *Yang--Mills instantons* (the Bogomol'nyi bound), and *Wigner's classification* of elementary particles as unitary irreducible representations of the non-compact Poincar#("\u{00E9}") group.

== Elliptic Complexes, Hodge Decomposition, and Calabi--Yau Geometry <p9-ih-sec-hodge>

An *elliptic complex* is a differential-operator complex whose principal-symbol
sequence at each nonzero cotangent vector is exact. The de Rham complex is
elliptic: at a nonzero covector $xi$ the symbol of $d$ is exterior multiplication
by $xi$ (up to a factor of $i$), and contraction by a vector $v$ with $xi(v)=1$
gives a contracting homotopy of this symbol sequence.

On a compact oriented Riemannian $n$-manifold $(M, g)$, the Hodge star $star : Omega^k(M) -> Omega^(n - k)(M)$ defines the $L^2$ inner product $chevron.l alpha, beta chevron.r := integral_M alpha and star beta$, the formal adjoint (codifferential) $d^* := (-1)^(n(k + 1) + 1) star d star : Omega^k(M) -> Omega^(k - 1)(M)$, and the *Hodge Laplacian* $Delta := d d^* + d^* d$.

#theorem("Hodge decomposition theorem")[
  On any compact oriented Riemannian manifold $(M, g)$:
  + A form $omega in Omega^k(M)$ is *harmonic* ($Delta omega = 0$) if and only if it is both closed ($d omega = 0$) and coclosed ($d^* omega = 0$).
  + The space $cal(H)^k(M) := ker(Delta|_(Omega^k))$ is finite-dimensional, and there is an $L^2$-orthogonal decomposition
    $
      Omega^k(M) = cal(H)^k(M) plus.o d(Omega^(k - 1)(M)) plus.o d^*(Omega^(k + 1)(M)).
    $
  + Consequently, every de Rham cohomology class in $H_("dR")^k(M)$ contains a *unique* harmonic representative: $cal(H)^k(M) tilde.equiv H_("dR")^k(M)$, yielding Poincar#("\u{00E9}") duality ($star : cal(H)^k(M) tilde.equiv cal(H)^(n - k)(M)$).
] <p9-ih-thm-hodge>

#proof[
  *(Harmonic $<=>$ closed and coclosed; uniqueness in cohomology).* Integrating by parts on compact $M$ gives
  $
    chevron.l Delta omega, omega chevron.r = chevron.l d^* d omega + d d^* omega, omega chevron.r = ||d omega||_(L^2)^2 + ||d^* omega||_(L^2)^2 >= 0,
  $
  so $Delta omega = 0 <=> d omega = 0$ and $d^* omega = 0$. The three subspaces $cal(H)^k$, $d Omega^(k - 1)$, and $d^* Omega^(k + 1)$ are mutually orthogonal because $chevron.l d alpha, d^* beta chevron.r = chevron.l d^2 alpha, beta chevron.r = 0$ and $cal(H)^k = ker d inter ker d^*$. The symbol of $Delta$ is $|xi|_g^2 "id"$: exterior multiplication and contraction by the metric dual of $xi$ have anticommutator $|xi|_g^2 id$. The elliptic Fredholm theorem for this self-adjoint Laplacian gives finite-dimensional kernel and image equal to the orthogonal complement of the kernel; elliptic regularity gives a smooth solution $u$ of $Delta u = omega - h$ for the harmonic projection $h$ of a smooth $omega$. Now $omega = h + d(d^* u) + d^*(d u)$. If $d omega=0$, the last summand vanishes since $d d^* d u=0$ and $||d^* d u||^2 = chevron.l d u, d d^* d u chevron.r$. A harmonic form that is exact is orthogonal to itself, so $h$ is the unique harmonic representative.
  The formulas for $d^*$ and $star^2$ show that $star$ carries closed, coclosed forms to closed, coclosed forms. If $h$ is a nonzero harmonic representative, its class pairs with $[star h]$ by $integral_M h and star h = ||h||_(L^2)^2 > 0$; this is the nondegeneracy of the de Rham duality pairing.
]

On a compact *K#("\u{00E4}")hler manifold* $M$ of complex dimension $m$ (carrying compatible complex structure $J$, metric $g$, and closed symplectic form $omega$), the exterior derivative splits as $d = partial + overline(partial)$ and the *K#("\u{00E4}")hler identities* give $Delta_d = 2 Delta_partial = 2 Delta_(overline(partial))$, forcing the *Hodge decomposition* $H^k(M, CC) = plus.o.big_(p + q = k) H^(p, q)(M)$ with symmetries $h^(p, q) = h^(q, p) = h^(m - p, m - q)$ (the *Hodge diamond*). A compact K#("\u{00E4}")hler manifold with vanishing first Chern class $c_1(M) = 0$ is a *Calabi--Yau manifold*: by *Yau's Theorem* (1978, solving the complex Monge--Amp#("\u{00E8}")re equation), every K#("\u{00E4}")hler class contains a unique *Ricci-flat* K#("\u{00E4}")hler metric---providing the $6$-dimensional compactification geometries of superstring theory, where *mirror symmetry* pairs Calabi--Yau $3$-folds $X, tilde(X)$ exchanging their Hodge diamonds $h^(1, 1)(X) = h^(2, 1)(tilde(X))$ and $h^(2, 1)(X) = h^(1, 1)(tilde(X))$.

== McKean--Singer Supertrace and the Atiyah--Singer Index Theorem <p9-ih-sec-index>

A bounded operator $D : cal(H)_+ -> cal(H)_-$ is *Fredholm* if its image is closed and its kernel and cokernel $"coker" D = cal(H)_- / "im" D$ are finite-dimensional. Its *analytic index* is $"ind"(D) := dim ker D - dim "coker" D$. For elliptic differential operators of order $m$ we use the bounded Sobolev realization from $H^m$ to $L^2$. For a self-adjoint $ZZ_2$-graded Dirac operator $D = mat(0, D^-; D^+, 0)$ on a compact even-dimensional spin manifold (where $D^- = (D^+)^*$ is the $L^2$ adjoint), $"ind"(D^+) = dim ker D^+ - dim ker D^-$.

#theorem("McKean\u{2013}Singer supertrace formula")[
  For any self-adjoint $ZZ_2$-graded elliptic differential operator $D = mat(0, (D^+)^*; D^+, 0)$ of positive order on a compact manifold, with $*$ denoting the $L^2$ adjoint (so $D^2 = mat((D^+)^* D^+, 0; 0, D^+ (D^+)^*)$ has discrete nonnegative spectrum with trace-class heat operator $e^(-t D^2)$ for $t > 0$), the *supertrace* is independent of $t > 0$ and equals the analytic index:
  $
    "Str"(e^(-t D^2)) := "Tr"(e^(-t (D^+)^* D^+)) - "Tr"(e^(-t D^+ (D^+)^*)) = "ind"(D^+) quad (forall t > 0).
  $
] <p9-ih-thm-mckean-singer>

#proof[
  Let $H_+ := (D^+)^* D^+$ and $H_- := D^+ (D^+)^*$. For every *nonzero* eigenvalue $lambda > 0$, the map $D^+ : E_lambda(H_+) -> E_lambda(H_-)$ is a linear isomorphism (with inverse $lambda^(-1) (D^+)^*$, since $H_- D^+ = D^+ H_+$ and $(D^+)^* D^+ v = lambda v$)! Therefore every nonzero eigenvalue $lambda > 0$ has *identical* multiplicity in $H_+$ and $H_-$, so its contributions $e^(-t lambda) dim E_lambda(H_+)$ and $e^(-t lambda) dim E_lambda(H_-)$ cancel identically in the supertrace for every $t > 0$! Only the zero eigenspaces survive, leaving $dim ker H_+ - dim ker H_- = dim ker D^+ - dim ker (D^+)^* = "ind"(D^+)$.
]

Taking the $t -> 0^+$ asymptotic expansion of the local heat kernel in @p9-ih-thm-mckean-singer expresses $"ind"(D^+)$ as an explicit integral of characteristic classes---the monumental *Atiyah--Singer Index Theorem* (1963):
- *Twisted Dirac Index:* For a Dirac operator $D_E^+$ coupled to a gauge vector bundle $E$ over a compact $2 m$-dimensional spin manifold $M$,
  $
    "ind"(D_E^+) = integral_M hat(A)(T M) and "ch"(E),
  $
  where $hat(A)(T M)$ is the $hat(A)$ characteristic class and $"ch"(E) = "tr"(exp(i F_E / (2 pi)))$ is the Chern character of the gauge curvature $F_E$. The general elliptic index theorem yields *Gauss--Bonnet--Chern* for the de Rham complex and *Hirzebruch--Riemann--Roch* for the Dolbeault complex. For a spin four-manifold and a rank-$r$ twist, the degree-four part of the displayed formula is
  $
    "ind"(D_E^+) = -frac(1, 8 pi^2) integral_M "tr"(F_E and F_E) - frac(r, 24) integral_M p_1(T M).
  $
  The first term is the gauge contribution to the index governing the *Adler--Bell--Jackiw chiral anomaly*. For the defining twist of an $"SU"(N)$ bundle it equals the instanton number defined below. The full index equals that number when the Pontryagin term vanishes, and subtracting $r$ times the untwisted Dirac index always isolates the gauge contribution.

== Yang--Mills Functional and the Bogomol'nyi Instanton Bound <p9-ih-sec-ym>

Let $P -> M$ be a principal $G$-bundle ($G = "SU"(N)$) over a compact oriented Riemannian $4$-manifold $M$ with connection $A$ and curvature $F_A in Omega^2(M, "ad" P)$ (#part-ref(<dg-extE-sec-principal>, [Part IX, geometric mechanics and gauge geometry])). On a $4$-manifold, the Hodge star satisfies $star^2 = +id$ on $2$-forms, splitting $F_A = F_A^+ + F_A^-$ into *self-dual* ($star F_A^+ = +F_A^+$) and *anti-self-dual* ($star F_A^- = -F_A^-$) parts.

#theorem("Bogomol'nyi topological energy bound for 4D Yang\u{2013}Mills")[
  Use the positive-definite pairing $(X,Y) |-> -"tr"(X Y)$ on $frak(s u)(N)$, with trace in the defining representation. Define the action $"YM"(A) := integral_M |F_A|^2 dif "vol" = -integral_M "tr"(F_A and star F_A)$ and the *instanton number* $k(P) := -frac(1, 8 pi^2) integral_M "tr"(F_A and F_A) in ZZ$. With our Chern--Weil convention this is the degree-four Chern character number of the associated defining bundle, or the negative of its second Chern number. Then for every connection $A$ on $P$,
  $
    "YM"(A) >= 8 pi^2 |k(P)|,
  $
  with equality *if and only if* $A$ is self-dual ($star F_A = F_A$, when $k >= 0$) or anti-self-dual ($star F_A = -F_A$, when $k <= 0$). Every (anti-)self-dual connection automatically solves the second-order Yang--Mills equations $d_A^* F_A = 0$.
] <p9-ih-thm-bogomolnyi>

#proof[
  Because $F_A^+$ and $F_A^-$ are pointwise $L^2$-orthogonal ($"tr"(F_A^+ and star F_A^-) = -"tr"(F_A^+ and F_A^-) = -"tr"(star F_A^+ and F_A^-) = -"tr"(F_A^+ and star F_A^-) = 0$),
  $
    "YM"(A) = ||F_A^+||_(L^2)^2 + ||F_A^-||_(L^2)^2, quad 8 pi^2 k(P) = ||F_A^+||_(L^2)^2 - ||F_A^-||_(L^2)^2.
  $
  Immediately, $"YM"(A) plus.minus 8 pi^2 k(P) = 2 ||F_A^(plus.minus)||_(L^2)^2 >= 0$, proving $"YM"(A) >= 8 pi^2 |k(P)|$ with equality iff $F_A^- = 0$ (self-dual) or $F_A^+ = 0$ (anti-self-dual). Finally, if $star F_A = plus.minus F_A$, the Bianchi identity $d_A F_A = 0$ immediately implies $d_A (star F_A) = plus.minus d_A F_A = 0$, hence $d_A^* F_A = 0$.
]

== Wigner's Classification of Poincar#("\u{00E9}") Representations <p9-ih-sec-wigner>

Every continuous unitary irreducible representation of a compact Lie group is finite-dimensional (#part-ref(<co4-xe-sec-compact>, [Part IX, Lie-group representations])). The connected *Poincar#("\u{00E9}") group cover* $cal(P)_+^arrow.t = RR^(1, 3) times.r "SL"(2, CC)$, by contrast, has no nontrivial finite-dimensional continuous unitary representations. Indeed, the real Lie algebra $frak(s l)_2(CC)$ is simple and noncompact: a nonzero map into $frak(u)(d)$ would embed it and give it a positive-definite invariant inner product, but the adjoint action of $mat(1, 0; 0, -1)$ has a nonzero real eigenvalue. So the connected Lorentz factor acts trivially. The remaining finite set of translation weights must be Lorentz invariant, and connectedness makes each weight Lorentz fixed; the only such weight is zero.

Wigner's classification organizes the unitary irreducible representations by Lorentz orbits and their stabilizers, as described by Mackey induction:
- The spectral measure of the abelian translation subgroup $RR^(1, 3)$ is concentrated on a single Lorentz orbit $cal(O)_(p_0)$. In the Lorentz signature $(-,+,+,+)$, $m^2 = -g(p_0,p_0) = (p_0^0)^2 - |bold(p)_0|^2$ is constant on that orbit.
- Choose a reference momentum $p_0 in cal(O)_(p_0)$ and let $H_(p_0) := { Lambda in "SL"(2, CC) | Lambda p_0 = p_0 }$ be its *little group* (stabilizer). Unitary irreducibles associated to $cal(O)_(p_0)$ correspond bijectively to those of $H_(p_0)$. In the usual positive-energy particle sectors:
  + *Massive particles ($m^2 > 0, p^0 > 0$):* Taking rest-frame $p_0 = (m, 0, 0, 0)$ gives $H_(p_0) = "SU"(2)$, whose unitary irreducibles are labeled by *spin* $s in {0, 1 / 2, 1, 3 / 2, dots}$ of dimension $2 s + 1$.
  + *Massless particles ($m^2 = 0, p != 0, p^0 > 0$):* Taking $p_0 = (E, 0, 0, E)$ gives the double cover of $"ISO"(2)$, namely $RR^2 times.r "U"(1)$ with $a in "U"(1)$ acting on $z in CC tilde.equiv RR^2$ by $z |-> a^2 z$. Indeed the stabilizer consists of matrices $mat(1, z; 0, 1) mat(a, 0; 0, a^(-1))$ with $|a|=1$. In a finite-dimensional unitary little-group representation, the finite set of translation weights is invariant under this rotation action, so every weight is zero. Its irreducibles therefore reduce to the one-dimensional characters $a |-> a^(2 h)$ with *helicity* $h in (1 / 2) ZZ$. Nontrivial translation action instead gives the infinite-dimensional continuous-spin sector.

#reference-note[
  Hodge theory and K#("\u{00E4}")hler/Calabi--Yau geometry follow Griffiths--Harris, *Principles of Algebraic Geometry*, and Huybrechts, *Complex Geometry*; McKean--Singer and Atiyah--Singer follow Berline--Getzler--Vergne, *Heat Kernels and Dirac Operators*, and Nakahara, *Geometry, Topology and Physics*; Yang--Mills instantons follow Donaldson--Kronheimer; Wigner's classification follows Weinberg, *The Quantum Theory of Fields*, Vol. 1, Chapter 2.
]

== Exercises <p9-ih-sec-exercises>

#exercise("Finite-dimensional Hodge theorem on a cochain complex")[
  Let $0 -> V^0 ->^(d_0) V^1 ->^(d_1) dots -> V^n -> 0$ be a finite-dimensional cochain complex of inner-product spaces with $d_(k + 1) compose d_k = 0$, adjoints $d_k^*$, and Laplacians $Delta_k := d_(k - 1) d_(k - 1)^* + d_k^* d_k$. Prove completely algebraically that $V^k = ker(Delta_k) plus.o "im"(d_(k - 1)) plus.o "im"(d_k^*)$ and $ker(Delta_k) tilde.equiv ker(d_k) / "im"(d_(k - 1))$.
] <p9-ih-exer-finite-hodge>

#exercise("Little group of a massless momentum")[
  Verify directly in Minkowski space $RR^(1, 3)$ that the stabilizer in $"SO"^+(1, 3)$ of the null vector $p_0 = (1, 0, 0, 1)$ is isomorphic to the $2$-dimensional Euclidean group $"ISO"(2) = RR^2 times.r "SO"(2)$.
] <p9-ih-exer-little-group>

#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": definition, theorem, example, remark, recall, proof-sketch, exercise, reference-note

= General Operator and Spectral Theory <p5-note-operators>
Chapter 8 proves the spectral theorem for compact self-adjoint operators, whose eigenvectors span the space. For a general
bounded operator on a nonzero complex Banach space, $sigma(T)$ can be any nonempty compact subset of $CC$ and need contain no
eigenvalues (@co4-xc-ex-shift). Analyticity of the resolvent yields the spectral radius formula, while for bounded self-adjoint
or normal Hilbert-space operators the continuous functional calculus and projection-valued measures replace an eigenbasis.
 For unbounded symmetric operators, domain choice governs self-adjointness and unitary one-parameter groups (Stone's
 theorem). Finally, Fredholm operators isolate invertibility modulo compact perturbations, and their integer index is
 invariant under such perturbations.

== Spectrum and Resolvent <co4-xc-sec-spectrum>

Let $X$ be a complex Banach space and $T in B(X)$ a bounded operator.

#recall("Resolvent convention and parts of the spectrum")[
  By @co4-u4-def-spectrum, for $T in B(X)$ the *resolvent set* $rho(T) = {lambda in CC : T - lambda I "is bijective"}$ is open and the *spectrum* is $sigma(T) = CC without rho(T)$; by @co4-u4-cor-inverse-closed (a) (open mapping), the inverse on $rho(T)$ is bounded. Here we adopt the sign convention $R_lambda (T) = (T - lambda I)^(-1) = -R(lambda) in B(X)$ (the negative of Core's $(lambda I - T)^(-1)$). The spectrum decomposes into the disjoint union of the *point spectrum* $sigma_p (T) = {lambda : T - lambda I "is not injective"}$, the *continuous spectrum* (injective, dense non-surjective range), and the *residual spectrum* (injective, non-dense range); for $T$ self-adjoint on a Hilbert space, $sigma(T) subset.eq RR$ and the residual spectrum is empty (18.102 Corollary 6.22).
] <co4-xc-def-spectrum>

#theorem([Analyticity of the resolvent])[
  Let $X != {0}$ be a complex Banach space and $T in B(X)$. Then $rho(T)$ is open, $lambda |-> R_lambda (T)$ is analytic on it, and $sigma(T)$ is compact and
  non-empty with $sigma(T) subset {lambda : |lambda| <= norm(T)}$.
] <co4-xc-thm-resolvent>
#proof-sketch[
  If $lambda_0 in rho(T)$ and $|lambda - lambda_0| < 1 / norm(R_(lambda_0))$, the Neumann series (18.102 Lemma 6.5)

  $
    R_lambda = sum_(n >= 0) (lambda - lambda_0)^n R_(lambda_0)^(n+1)
  $
   converges in $B(X)$, so $rho(T)$ is open and
  $R$ is analytic; for $|lambda| > norm(T)$ the series in $(lambda^(-1) T)^n$ converges with $norm(R_lambda) <= (|lambda| - norm(T))^(-1)$, so $sigma(T)$ is bounded, and it
  is closed because the invertible operators are open. Emptiness is excluded by Hahn--Banach and Liouville's theorem: if $sigma(T) = emptyset$, then for every $x in X$ and $ell in X^*$ the scalar function
  $lambda |-> ell(R_lambda x)$ is entire and vanishes at infinity, hence identically $0$ by Liouville's theorem. Since $X^*$ separates points of $X$ (@co4-u4-cor-norming(b)), $R_lambda x = 0$ for all $x in X$, contradicting $R_lambda (T - lambda I) = I$ when $X != {0}$. This is 18.102 Theorem 6.4.
]

#recall("Gelfand Limit and Neumann Upper Bound")[
  By @co4-u4-thm-spectral-radius (parts (a)--(b)), for any $T in B(X)$ on a complex Banach space $X != {0}$, the limit
  $r_0 (T) = lim_(n -> oo) norm(T^n)^(1\/n) = inf_(n >= 1) norm(T^n)^(1\/n)$ exists in $[0, norm(T)]$, the Neumann
  series $(lambda I - T)^(-1) = sum_(n >= 0) lambda^(-(n+1)) T^n$ converges in $B(X)$ for $|lambda| > r_0 (T)$, and
  consequently $r(T) <= r_0 (T)$. Here we complete the infinite-dimensional lower bound deferred by
  @co4-u4-rem-spectral-scope.
]

#theorem([Spectral radius formula])[
  For $T in B(X)$ (with $X != {0}$), the *spectral radius* $r(T) = sup {|lambda| : lambda in sigma(T)}$ satisfies
  $ r(T) = lim_(n -> oo) norm(T^n)^(1\/n) = inf_(n >= 1) norm(T^n)^(1\/n), $
  and the supremum is attained.
] <co4-xc-thm-spectral-radius>
#proof-sketch[
  By @co4-u4-thm-spectral-radius (parts (a)--(b)), $r_0 = lim_(n -> oo) norm(T^n)^(1\/n) = inf_(n >= 1) norm(T^n)^(1\/n)$ exists,
  $r(T) <= r_0$, and for $|lambda| > norm(T)$ (indeed for $|lambda| > r_0$) the resolvent has the norm-convergent
  Laurent expansion $R_lambda = -(lambda I - T)^(-1) = -sum_(n >= 0) T^n \/ lambda^(n+1)$. Conversely, for any
  $s > r(T)$, the resolvent is analytic on $|lambda| > r(T)$ by @co4-xc-thm-resolvent. Cauchy's coefficient estimate
  for this Laurent expansion at infinity gives $norm(T^n) <= M(s) s^n$, where
  $M(s) = s sup_(|lambda|=s) norm(R_lambda)$. Thus $r_0 <= s$ for every $s > r(T)$, so $r_0 <= r(T)$ and equality
  follows. By @co4-xc-thm-resolvent, $sigma(T)$ is nonempty and compact, so the supremum is a maximum. This is 18.102
  Definition 6.6 and Theorem 6.8.
]

#example([The unilateral shift: spectrum and index])[
  On $H = l^2(NN)$ with basis $(e_n)_(n >= 0)$ let $S e_n = e_(n+1)$. Then $S$ is an isometry with $norm(S) = 1$,
  $op("ker") S = 0$ and $overline(op("im") S) = {e_0}^perp$, so $S$ is injective with one-dimensional cokernel.
  For $|lambda| < 1$, the left shift $S^*$ has eigenvector
  $
    v_lambda = sum_(n >= 0) lambda^n e_n
  $
  with eigenvalue
  $lambda$. Thus $v_lambda in ker((S - overline(lambda) I)^*)$, so $S - overline(lambda) I$ is not surjective; the open disk
  is invariant under conjugation and hence lies in $sigma(S)$. On $|lambda| = 1$, the unit vectors

  $
    x_N = N^(-1\/2) sum_(n < N) lambda^(-n) e_n
  $
   satisfy $(S - lambda) x_N -> 0$.
  For $|lambda| > 1$, $S - lambda = -lambda (I - S \/ lambda)$ is invertible, so $sigma(S) = {|lambda| <= 1}$.
  For $lambda != 0$, the coordinate equation $S x = lambda x$ forces every coordinate of $x$ to vanish; injectivity
  handles $lambda=0$, so $sigma_p (S)=emptyset$.
] <co4-xc-ex-shift>

== The Continuous Functional Calculus <co4-xc-sec-functional-calculus>

#theorem([Continuous functional calculus])[
  Let $T in B(H)$ be self-adjoint on a Hilbert space. There is a unique unital $*$-homomorphism
  $Phi : C(sigma(T)) -> B(H)$ with $Phi(1) = I$ and $Phi(op("id")) = T$, where $op("id")(lambda) = lambda$; it is isometric,
  so
  $
    norm(Phi(f)) = norm(f)_oo = sup_(lambda in sigma(T)) |f(lambda)|,
  $
  and its image is the $C^*$-algebra generated by
  $T$ and $I$. Moreover $sigma(f(T)) = f(sigma(T))$ for every $f in C(sigma(T))$, and $f(T)$ is self-adjoint exactly when
  $f$ is real-valued.
] <co4-xc-thm-fc>
#proof-sketch[
  For a polynomial $p$ put $Phi(p) = p(T)$; self-adjointness gives $norm(p(T)) = norm(p)_oo$ on $sigma(T)$, because
  $norm(q(T)) = r(q(T))$ for the normal operator $q(T) = p(T)^* p(T)$. By Stone--Weierstrass the polynomials are dense in
  $C(sigma(T))$, so $Phi$ extends uniquely to an isometric $*$-homomorphism, and $sigma(f(T)) = f(sigma(T))$ follows from
  invertibility of $f(T) - mu = (f - mu)(T)$. This is the Gelfand--Naimark construction; 18.102 does not contain it.
]

== The Spectral Theorem: Projection-Valued Measures <co4-xc-sec-spectral-thm>

#definition([Resolution of the identity])[
  Let $H$ be a Hilbert space. A *resolution of the identity* (or *projection-valued measure*) on a measurable space
  $(Omega, cal(B))$ is a map $E : cal(B) -> B(H)$ into orthogonal projections with $E(emptyset) = 0$, $E(Omega) = I$,
  $E(Delta inter Delta') = E(Delta) E(Delta')$, such that $Delta |-> lr(chevron.l  E(Delta) x, y  chevron.r)$ is a complex measure for all $x, y$.
  For bounded measurable $f$ the operator $integral f dif E$ is defined by

  $
    lr(chevron.l  (integral f dif E) x, y  chevron.r) &= integral f dif lr(chevron.l  E x, y  chevron.r) \
    norm(integral f dif E) &<= sup_omega |f(omega)|.
  $
] <co4-xc-def-pvm>

#theorem([Spectral theorem, bounded self-adjoint case])[
  Let $H$ be a separable Hilbert space and $T in B(H)$ self-adjoint. Then there is a unique resolution of the identity
  $E$ on the Borel subsets of $sigma(T) subset RR$ with
  $
    T = integral lambda dif E(lambda),
  $
  and for every
  $f in C(sigma(T))$ one has
  $
    f(T) = integral f dif E,
  $
  the calculus of @co4-xc-thm-fc. There are also a finite Borel
  measure $mu$ on $sigma(T)$ and a measurable multiplicity function $m : sigma(T) -> NN union {oo}$, together with a
  unitary
  $
    U : H -> integral^(plus.o)_(sigma(T)) CC^(m(lambda)) dif mu(lambda),
  $
  such that
  $ (U T U^(-1) g)(lambda) = lambda g(lambda). $ The infinite-dimensional fiber is $ell^2(NN).$
] <co4-xc-thm-spectral-selfadjoint>
#proof-sketch[
  For $x, y$ the map $f |-> lr(chevron.l  f(T) x, y  chevron.r)$ is a bounded linear functional on $C(sigma(T))$, so by Riesz--Markov it is
  integration against a complex measure $mu_(x, y)$; multiplicativity gives $mu_(x, y)(Delta) = lr(chevron.l  E(Delta) x, y  chevron.r)$ for a
  projection-valued measure $E$, and density of step functions identifies $T$ with $integral lambda dif E(lambda)$. The
  multiplication model is the spectral representation of the $C^*$-algebra generated by $T$; both are cited, not proved.
]

#theorem([Spectral theorem, bounded normal case])[
  Let $N in B(H)$ be normal, $N^* N = N N^*$, on a separable Hilbert space. Then there is a unique resolution of the
  identity $E$ on the Borel subsets of $sigma(N) subset CC$ with
  $
    N &= integral z dif E(z) \
    f |-> f(N) &= integral f dif E
  $
  is an isometric $*$-isomorphism from $C(sigma(N))$ onto the $C^*$-algebra generated by $N$ and $I$. On bounded Borel
  functions, the integral is a contractive $*$-homomorphism into the von Neumann algebra generated by $N$ and $I$;
  $norm(integral f dif E)$ is the $E$-essential supremum of $|f|$, so the map is isometric modulo $E$-null sets.
  In particular $norm(N) = r(N) = sup {|z| : z in sigma(N)}$, and $N$ is unitary if and only if
  $sigma(N) subset {|z| = 1}$.
] <co4-xc-thm-spectral-normal>
#proof-sketch[
  A normal operator generates a commutative $C^*$-algebra, so the Gelfand--Naimark theorem applies as in the self-adjoint
  case with $C(sigma(N))$ and $z$ in place of $C(sigma(T))$ and $lambda$; the Borel extension uses monotone limits. The
  statement is cited, not proved.
]

#remark("Spectral multiplicity can vary")[
  A fixed multiplicity $N$ is possible exactly when $m(lambda)=N$ for $mu$-almost every $lambda$; the multiplicity-free
  (cyclic) case is the special case $N=1$. For $T:CC^3->CC^3$ given by $T(x_0,x_1,x_2)=(0,x_1,x_2)$, the eigenspaces
  at $0$ and $1$ have dimensions $1$ and $2$, respectively. Thus $m(0)=1$ and $m(1)=2$, so a single fixed multiplicity
  does not describe this operator.
]

== Unbounded Self-Adjoint Operators <co4-xc-sec-unbounded>

#definition([Symmetric, self-adjoint, essentially self-adjoint])[
  An *unbounded operator* on $H$ is a linear map $T : D(T) -> H$ on a linear subspace $D(T) subset H$. It is *densely
  defined* if $D(T)$ is dense and *closed* if its graph is closed in $H plus.o H$; a densely defined symmetric operator is
  *closable*, its closure being the graph closure. For a densely defined $T$, the *adjoint* $T^*$ has as domain the $y$ for which
  $x |-> lr(chevron.l T x, y chevron.r)$ is continuous on $D(T)$ in the norm of $H$; $T^* y$ is the unique vector with
  $lr(chevron.l T x, y chevron.r) = lr(chevron.l x, T^* y chevron.r)$ for all $x in D(T)$. A densely defined $T$ is
  *symmetric* if $T subset.eq T^*$, equivalently if $lr(chevron.l T x, y chevron.r) = lr(chevron.l x, T y chevron.r)$ on
  $D(T)$; it is *self-adjoint* if $T = T^*$, domains included, and *essentially self-adjoint* if it has self-adjoint closure.
  The *deficiency indices* are $n_plus.minus (T) = op("dim") op("ker")(T^* minus.plus i)$, and a closed densely defined
  symmetric operator is self-adjoint exactly when $n_+ = n_- = 0$.
] <co4-xc-def-unbounded>

#example([Momentum operator: whole line versus half-line])[
  On $H = L^2(RR)$ let $P x = -i d x \/ d t$ on the Sobolev domain $H^1(RR)$; with the course's Fourier convention, the transform conjugates $P$ to
  multiplication by $2 pi xi$, a self-adjoint operator on its natural domain. On $C_c^oo (RR)$ the same
  formula is symmetric with closure $P$, hence essentially self-adjoint, with deficiency indices $(0, 0)$. On $(0, oo)$
  the operator $T = -i d \/ d t$ on $C_c^oo (0, oo)$ has deficiency indices $(1, 0)$: $T^* psi = i psi$ has the
  square-integrable solution $e^(-t)$, while $T^* psi = -i psi$ has only $e^t$, which is not square-integrable. Unequal
  indices exclude any self-adjoint extension, unlike $-d^2 \/ d t^2$, whose half-line indices $(1, 1)$ give a one-parameter
  family of extensions; thus symmetry alone does not ensure self-adjointness, which depends on the domain's boundary conditions.
] <co4-xc-ex-momentum>

#theorem([Stone's theorem])[
  Let $t |-> U_t$ be a strongly continuous one-parameter group of unitaries on $H$: each $U_t$ is unitary,
  $U_(s+t) = U_s U_t$ and $t |-> U_t x$ is continuous for every $x in H$. Then there is a unique self-adjoint operator
  $A$, possibly unbounded, with $U_t = e^(i t A)$ for all $t in RR$, and conversely every self-adjoint $A$ defines such a
  group. The generator is $A x = lim_(t -> 0) (U_t x - x) \/ (i t)$ on the domain where the limit exists in $H$.
] <co4-xc-thm-stone>
#proof-sketch[
  The spectral theorem applied to the strongly continuous unitary representation $t |-> U_t$ of $RR$ gives a
  projection-valued measure $E$ on $RR$ with
  $
    U_t &= integral e^(i t lambda) dif E(lambda) \
    A &= integral lambda dif E(lambda)
  $
   is self-adjoint with $U_t = e^(i t A)$; uniqueness follows by differentiating at
  $t = 0$. The resolvent proof via Hille--Yosida is cited, not proved.
]

== Fredholm Operators and the Index <co4-xc-sec-fredholm>

#definition([Fredholm operator and index])[
  Let $X, Y$ be Banach spaces and $T in B(X, Y)$. Then $T$ is *Fredholm* if $op("ker") T$ is finite
  dimensional, $op("im") T$ is closed, and $op("coker") T = Y \/ op("im") T$ is finite dimensional; the *index* is
  $ op("ind")(T) = op("dim") op("ker") T - op("dim") op("coker") T in ZZ. $
] <co4-xc-def-fredholm>

#theorem([Atkinson])[
  Let $X$ be a Banach space and $T in B(X)$. Then $T$ is Fredholm if and only if there is $S in B(X)$ with $S T - I$ and
  $T S - I$ compact. For infinite-dimensional $X$, this means the class of $T$ in the Calkin algebra $B(X) \/ K(X)$ is
  invertible. For $T in B(X, Y)$ the same parametrix criterion holds with $S in B(Y, X)$ and $S T - I_X$, $T S - I_Y$ compact.
] <co4-xc-thm-atkinson>
#proof-sketch[
  If $T$ is Fredholm, choose a closed complement to its finite-dimensional kernel and a finite-dimensional complement to
  its closed range. The restriction of $T$ to the kernel complement is an isomorphism onto the range; extending its
  inverse by zero on the range complement gives $S$ with both differences of finite rank, hence compact. Conversely, invertibility modulo compact operators forces finite-dimensional
  kernel and cokernel and closed range. The theorem is cited, not proved.
]

#theorem([Stability of the index])[
  The Fredholm operators form an open subset of $B(X)$, on which $op("ind")$ is locally constant. In particular
  $op("ind")(T + K) = op("ind")(T)$ for every Fredholm $T$ and compact $K$. If $S$ and $T$ are Fredholm and their
  composition is defined, then $T S$ is Fredholm and $op("ind")(T S) = op("ind")(T) + op("ind")(S)$.
] <co4-xc-thm-index>
#proof-sketch[
  For infinite-dimensional $X$, @co4-xc-thm-atkinson gives openness as the preimage of the open set of invertibles in the
  Calkin algebra (in finite dimension every operator is Fredholm). To see local constancy, split the domain into the kernel and a closed complement, and the target into the
  range and a finite-dimensional complement. For any nearby operator the block from the kernel complement to the range
  remains invertible. Block elimination reduces its index to that of a map from the original kernel to the original range
  complement, which is their dimension difference independently of that map. The compact-perturbation statement now
  follows along the Fredholm path $T + t K$. Composing parametrices shows the product is Fredholm, and the
  kernel-cokernel exact sequence for the composition gives additivity; we cite that argument without proof.
]

#example([The shift has index $-1$])[
  For the shift $S$ of @co4-xc-ex-shift, $op("ker") S = 0$ and $op("coker") S$ is one-dimensional, so
  $op("ind")(S) = 0 - 1 = -1$; the adjoint $S^*$ has kernel spanned by $e_0$, so $op("ind")(S^*) = +1$. Moreover
  $S^* S = I$ while $S S^* = I - P_0$ with $P_0$ the rank-one projection onto $e_0$: $S$ is invertible modulo compact
  operators, as @co4-xc-thm-atkinson requires, yet not invertible, and its index is the obstruction.
] <co4-xc-ex-index>

#remark([What 18.102 proves, and where these notes go further])[
  18.102 #("\u{00A7}")6.4 proves the Fredholm alternative for compact $T$: for $lambda != 0$, $T - lambda$ is injective if and only if
  it is surjective, and it is Fredholm of index $0$ (Remark 6.33). That is the index-zero case of @co4-xc-thm-index, since
  $T - lambda = -lambda (I - T \/ lambda)$ is a compact perturbation of $-lambda I$; the rest of these notes are outside
  18.102.
] <co4-xc-rem-scope>

== Exercises <co4-xc-sec-exercises>

#exercise([Resolvent identity])[(foundational) Show that for $lambda, mu in rho(T)$,
  $ R_lambda - R_mu = (lambda - mu) R_lambda R_mu, $
  and deduce that $lambda |-> R_lambda$ is analytic.] <co4-xc-exer-resolvent>

#exercise([Spectrum of a compact operator])[Show that a compact $T in B(X)$ with $X$ infinite dimensional has
  $0 in sigma(T)$, and that every non-zero point of the spectrum is an eigenvalue of finite multiplicity.] <co4-xc-exer-compact>

#reference-note[
  18.102 #("\u{00A7}")6.1 covers the spectrum and its parts (@co4-xc-def-spectrum), together with @co4-xc-thm-resolvent and @co4-xc-thm-spectral-radius (Theorem 6.4,
  Definition 6.6, Theorem 6.8); #("\u{00A7}")6.2--6.3 the compact-operator theory and the spectral theorem for compact self-adjoint
  operators (Theorem 6.28), cited by Chapter #part-ref(<co4-unit-functional>, [Part VI's functional-analysis chapter])\; #("\u{00A7}")6.4 the Fredholm alternative (Theorem 6.31). The
  projection-valued spectral theorem, the calculus for normal operators, Stone's theorem, Atkinson's theorem and the stability of the index are cited, not proved.
]

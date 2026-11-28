#import "/notes/common/template.typ": definition, theorem, lemma, proposition, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note
#import "/notes/common/template.typ": pdf-math-align, pdf-math-break
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/09-differential-geometry/lib.typ": reading-guide

= Vector bundles and connections <dg-ch03>

On $RR^n$, differentiating a vector field $Y$ along $X$ simply means applying $X$ to each component function $Y^k$. On a smooth manifold $M$---or more generally on a smooth vector bundle $E -> M$ whose fibers $E_p$ and $E_q$ at distinct points $p != q$ are separate vector spaces with no canonical identification---componentwise differentiation fails as soon as we change local bases: if $e' = e g$ and $s' = g^(-1) s$, the product rule introduces an inhomogeneous derivative term $dif(g^(-1)) s$.

How do we supply the minimal extra structure---a *connection*---needed to differentiate sections intrinsically, compare fibers along curves by parallel transport, and measure the failure of path-transport around small loops to return vectors to themselves?

#prerequisites[
  - *Formal Part IX Chapters 1 & 3:* Smooth manifolds, partitions of unity, patching smooth sections, tangent bundles, and the Lie bracket (@dg-def-atlas, @dg-ch01-thm-partition-unity, @dg-ch01-prop-patching, @dg-def-tangent, @dg-def-lie-bracket); differential forms, pullbacks, and exterior derivatives (@dg-def-form, @dg-def-exterior-derivative, @dg-thm-exterior-calculus).
  - *Formal linear algebra and ODEs (Parts IV & VIII):* Vector spaces, duals, endomorphism algebras, and tensor products from Part IV (#part-ref(<co3-unit-modules>, [Modules and Vector Spaces]), #part-ref(<co3-unit-operators>, [Linear Operators and Structure])); local existence and uniqueness of linear ODEs on compact intervals from Part VIII (#part-ref(<de-ode-picard-lindelof>, [Picard--Lindel#("\u{00F6}")f])).
  - *Informal intuition (for motivation only):* Embedded surfaces in $RR^3$ (projecting ambient directional derivatives onto tangent planes) motivate connections without entering Core proofs.
]

#reading-guide((
  (
    [Vector bundles, frames, and nontrivial twists],
    [Lee, *Introduction to Smooth Manifolds*, 2nd ed., Ch. 10, pp. 249--265; MIT OCW 18.965, L6--7],
    [@dg-ch03-sec-bundles],
  ),
  (
    [Covariant derivatives, local connection forms, and curvature],
    [Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Ch. 4, pp. 85--113; MIT OCW 18.965, L8],
    [@dg-ch03-sec-connection],
  ),
  (
    [Parallel transport and holonomy],
    [Lee, *Introduction to Riemannian Manifolds*, Ch. 4; Kobayashi--Nomizu, Vol. I, Ch. II],
    [@dg-ch03-sec-transport],
  ),
))

== Vector bundles <dg-ch03-sec-bundles>

A smooth vector bundle glues copies of $RR^r$ smoothly over open patches of $M$ using invertible matrix-valued transition maps on overlaps, generalizing the tangent bundle $T M$ and cotangent bundle $T^* M$ of Chapter 1.

#definition("Smooth vector bundle")[
  A *smooth rank-$r$ vector bundle* over $M$ consists of a smooth manifold $E$ (the *total space*) and a
  smooth surjection $pi : E -> M$ (the *projection*) such that each fiber $E_p = pi^(-1)(p)$ carries a real vector space structure and $E$ is locally trivialized over $M$:
  $
    &forall p in M, exists U "open with" p in U, \
    &quad exists Phi : pi^(-1)(U) -> U times RR^r "diffeomorphism", \
    &quad op("pr")_1 compose Phi = pi quad "and" quad forall q in U, (Phi|_(E_q) "is linear").
  $
  On an overlap $U_i inter U_j$, transition between two local trivializations has the form $(q, v) |-> (q, g_(i j)(q) v)$ for smooth *transition functions* $g_(i j) : U_i inter U_j -> op("GL")_r (RR)$ satisfying the cocycle law $g_(i k)(q) = g_(i j)(q) g_(j k)(q)$ for all $q in U_i inter U_j inter U_k$. A *smooth section* is a smooth map $s : M -> E$ with $pi compose s = op("id")_M$; the space of smooth sections is written $Gamma(E)$.
] <dg-def-vector-bundle>

A local trivialization over $U$ determines a *local frame* $(e_1, ..., e_r)$ of sections over $U$ by pulling back the standard basis of $RR^r$; conversely, $r$ pointwise linearly independent sections on $U$ determine a local trivialization. Thus $E$ is globally trivial ($E tilde.equiv M times RR^r$) *if and only if* $E$ admits a global smooth frame. Unlike topological covering spaces in Part V, where path lifting uses no differential structure and requires no auxiliary choice, a general vector bundle has no canonical flat horizontal splitting between neighboring fibers.

#example("Sections as geometric fields")[
  A smooth vector field is a section of $T M$, a $1$-form is a section of $T^* M$,
  and a Riemannian metric is a section of $op("Sym")^2 (T^* M)$. In any local frame $(e_1, ..., e_r)$ over $U$, a section $s in Gamma(E)$ writes uniquely as $s = sum_(a=1)^r s^a e_a$ with smooth coefficient functions $s^a : U -> RR$. Under a change of frame $e'_b = sum_a g^a_b e_a$, the column vector of components transforms inversely by $s' = g^(-1) s$.
] <dg-ex-sections>

#example("The M\u{00F6}bius line bundle has no global frame")[
  Cover the circle $S^1 = {e^(i theta) : theta in RR}$ by two open arcs $U_1 = {e^(i theta) : -0.1 < theta < pi + 0.1}$ and $U_2 = {e^(i theta) : pi - 0.1 < theta < 2 pi + 0.1}$. Their overlap $U_1 inter U_2$ has two connected components: $I_0$ near $theta = 0$ and $I_pi$ near $theta = pi$. Define the *M#("\u{00F6}")bius line bundle* $L -> S^1$ by gluing $U_1 times RR$ to $U_2 times RR$ with transition function $g_(1 2) = +1$ on $I_0$ and $g_(1 2) = -1$ on $I_pi$.

  Any global smooth section corresponds to smooth functions $f_1 : U_1 -> RR$ and $f_2 : U_2 -> RR$ with $f_1 = f_2$ near $0$ and $f_1 = -f_2$ near $pi$. The real-valued function on $[0, 2 pi]$ given by $f_1(e^(i theta))$ on $[0, pi]$ and $-f_2(e^(i theta))$ on $[pi, 2 pi]$ is continuous at $pi$ by the second relation. Its value at $2 pi$ is the negative of its value at $0$ by the first relation. By the intermediate value theorem it vanishes somewhere, so the section vanishes somewhere on $S^1$. Hence $L$ has no global frame.
] <dg-ex-mobius-bundle>

== Covariant derivatives and local connection forms <dg-ch03-sec-connection>

Why can we not simply differentiate the component vector $(s^1, ..., s^r)$ of a section in a local frame? Because $s' = g^(-1) s$ implies
$ dif s' = g^(-1) (dif s) + dif(g^(-1)) s, $
so setting the directional derivative equal to $(X(s^1), ..., X(s^r))$ in one frame produces a completely different section in another frame whenever $dif g != 0$. To get an intrinsic directional derivative, we axiomatize the $RR$-linear Leibniz rule that any directional derivative must obey.

#definition("Connection on a vector bundle")[
  A *connection* (or *covariant derivative*) on a smooth vector bundle $E -> M$ is an $RR$-bilinear map
  $
    nabla : frak(X)(M) times Gamma(E) -> Gamma(E), quad (X, s) |-> nabla_X s,
  $
  that is $C^oo (M)$-linear in $X$ and obeys the Leibniz rule in $s$:
  $
    &forall X in frak(X)(M), forall s in Gamma(E), forall f in C^oo (M), \
    &quad nabla_(f X) s = f nabla_X s quad "and" quad nabla_X (f s) = X(f) s + f nabla_X s.
  $
  Equivalently, $nabla$ is an $RR$-linear map $nabla : Gamma(E) -> Omega^1 (M; E)$ (sections of $T^* M times.o E$) satisfying $nabla(f s) = dif f times.o s + f nabla s$.
] <dg-def-connection>

Both axioms in @dg-def-connection are indispensable: $C^oo (M)$-linearity in $X$ ensures that $(nabla_X s)(p)$ depends only on the single vector $X_p in T_p M$ (not on how $X$ behaves away from $p$), while the Leibniz rule in $s$ prevents $nabla$ from collapsing to a zero-order algebraic endomorphism of $E$.

#example("Trivial connections and tangential projection on S^2")[
  + On a trivial bundle $E = M times RR^r$, componentwise differentiation $nabla^0_X (s^1, ..., s^r) = (X(s^1), ..., X(s^r))$ satisfies both axioms and is the *trivial flat connection* associated to the standard global frame.
  + On $T S^2 subset.eq T RR^3$, any smooth vector fields $X, Y in frak(X)(S^2)$ extend locally to $RR^3$; differentiating $Y$ componentwise in $RR^3$ gives $D_X Y$, which generally points slightly off $T S^2$ (for example along the normal $x$). Taking its orthogonal projection $(D_X Y)^perp_"tan" = D_X Y - (D_X Y dot x) x$ defines a genuine connection on $T S^2$.
] <dg-ex-connections-basic>

On an arbitrary smooth vector bundle over a manifold, we construct global connections by patching local trivial connections over trivializing charts.

#recall("Smooth partitions of unity and patching")[
  By @dg-ch01-thm-partition-unity and @dg-ch01-prop-patching, any open cover $(U_i)$ of $M$ admits a locally finite smooth partition of unity $(rho_i)$ with $op("supp")(rho_i) subset.eq U_i$ and $sum_i rho_i = 1$, allowing smooth local sections weighted by $rho_i$ to patch globally.
]

#theorem("Existence of smooth connections")[
  Every smooth vector bundle $E -> M$ admits a smooth connection. Moreover, the set of all connections $op("Conn")(E)$ is an affine space modeled on the vector space $Omega^1 (M; op("End")(E))$ of $op("End")(E)$-valued $1$-forms:
  $
    &forall nabla, tilde(nabla) in op("Conn")(E), exists! A in Omega^1 (M; op("End")(E)), quad tilde(nabla) = nabla + A, \
    &forall nabla in op("Conn")(E), forall A in Omega^1 (M; op("End")(E)), quad nabla + A in op("Conn")(E).
  $
] <dg-thm-connection-existence>

*Proof strategy.* Choose local trivializations $(U_i)$ with local trivial connections $nabla^i$ and a subordinate smooth partition of unity $(rho_i)$, and set $nabla_X s = sum_i rho_i nabla^i_X s$. The partition identity $sum_i rho_i = 1$ preserves the Leibniz coefficient $X(f) s$, while subtracting two connections cancels the inhomogeneous Leibniz term $X(f) s$ and leaves a $C^oo (M)$-bilinear endomorphism-valued $1$-form.

#proof[
  Choose a locally finite trivializing cover $(U_i)$ of $E$ and a subordinate smooth partition of unity $(rho_i)$. On each $U_i$, pick a local frame and let $nabla^i$ be the corresponding componentwise trivial connection on $E|_(U_i)$. Since $op("supp")(rho_i) subset.eq U_i$, each product $rho_i nabla^i_X s$ extends smoothly by zero outside $U_i$, and local finiteness makes
  $
    nabla_X s = sum_i rho_i nabla^i_X s
  $
  a well-defined smooth section of $E$. For any $f in C^oo (M)$, termwise linearity gives
  $
    nabla_(f X) s = sum_i rho_i nabla^i_(f X) s = f sum_i rho_i nabla^i_X s = f nabla_X s,
  $
  and using $sum_i rho_i = 1$ gives
  $
    nabla_X (f s) #pdf-math-align = sum_i rho_i (X(f) s + f nabla^i_X s) #pdf-math-break
    #pdf-math-align = (sum_i rho_i) X(f) s + f sum_i rho_i nabla^i_X s = X(f) s + f nabla_X s.
  $
  Now let $nabla$ and $tilde(nabla)$ be any two connections on $E$, and set $A(X) s = tilde(nabla)_X s - nabla_X s$, so that $tilde(nabla) = nabla + A$ (which determines $A$ uniquely). Clearly $A$ is $C^oo (M)$-linear in $X$, and
  $
    A(X)(f s) = (X(f) s + f tilde(nabla)_X s) - (X(f) s + f nabla_X s) = f A(X) s,
  $
  so $A$ is $C^oo (M)$-linear in $s$ as well, meaning $A in Omega^1 (M; op("End")(E))$. Conversely, for any $A in Omega^1 (M; op("End")(E))$, $(nabla + A)_(f X) s = f (nabla + A)_X s$ and $(nabla + A)_X (f s) = X(f) s + f (nabla + A)_X s$, so $nabla + A in op("Conn")(E)$ and $op("Conn")(E)$ is an affine space over $Omega^1 (M; op("End")(E))$.
]

#example("A connection on the Mobius line")[
  On the M#("\u{00F6}")bius line bundle $L -> S^1$ (@dg-ex-mobius-bundle), the transition function $g_(1 2) = plus.minus 1$ on the two overlap components is locally constant, so $dif g_(1 2) = 0$. The componentwise trivial connections $nabla^1$ on $U_1$ and $nabla^2$ on $U_2$ therefore agree identically on $U_1 inter U_2$ and glue directly into a global connection on $L$, even though $L$ admits no global frame.
] <dg-ex-mobius-connection>

To express any connection $nabla$ inside a local frame $e = (e_1, ..., e_r)$ on $U$, expand $nabla_X e_b = sum_(a=1)^r A^a_b (X) e_a$, which defines an $r times r$ matrix $A = (A^a_b)$ of smooth $1$-forms on $U$ called the *local connection form*. For any section $s = sum_b s^b e_b$, the Leibniz rule gives
$ nabla s = sum_a (dif s^a + sum_b A^a_b s^b) times.o e_a, $
abbreviated in matrix form as $nabla s = dif s + A s$.

#proposition("Gauge transformation of local connection forms")[
  Under a change of local frame $e' = e g$ ($g : U inter U' -> op("GL")_r (RR)$), where section components transform by $s = g s'$, the local connection $1$-form transforms by
  $
    A' = g^(-1) A g + g^(-1) dif g.
  $
] <dg-prop-gauge-law>

#proof[
  Expanding $nabla s = dif(g s') + A(g s') = (dif g) s' + g dif s' + A g s' = g (dif s' + (g^(-1) A g + g^(-1) dif g) s')$ and comparing with $nabla s = g (dif s' + A' s')$ yields the formula.
]

#remark("Why local connection forms are not tensors")[
  The inhomogeneous derivative term $g^(-1) dif g$ in @dg-prop-gauge-law confirms why $A$ itself is not a tensor: at any single point $p$, one can choose a frame change $g$ with $g(p) = I$ and $dif g_p = -A_p$ to make $A'_p = 0$, yet $dif A$ cannot simultaneously be zeroed unless curvature vanishes. By contrast, the difference $A - tilde(A)$ of two connections cancels $g^(-1) dif g$ and transforms tensorially by $g^(-1) (A - tilde(A)) g$, matching $Omega^1 (M; op("End")(E))$.
] <dg-rem-connection-not-tensor>

On Euclidean space, mixed partial derivatives commute: $D_X D_Y s - D_Y D_X s - D_([X, Y]) s = 0$. For a general connection $nabla$, second covariant derivatives fail to commute, and their failure turns out to be purely algebraic (tensorial) in $X$, $Y$, and $s$!

#definition("Curvature of a connection")[
  The *curvature* of a connection $nabla$ on $E -> M$ is the operator $R^nabla$ defined on $X, Y in frak(X)(M)$ and $s in Gamma(E)$ by
  $
    R^nabla (X, Y) s = nabla_X nabla_Y s - nabla_Y nabla_X s - nabla_([X, Y]) s.
  $
] <dg-def-curvature-connection>

At first glance, $R^nabla (X, Y) s$ looks like a second-order differential operator on $s$. Remarkably, every derivative of $f$ cancels when replacing $X$, $Y$, or $s$ by $f X$, $f Y$, or $f s$, so $R^nabla (X, Y) s$ at a point $p$ depends only on the pointwise values $X_p$, $Y_p$, and $s_p$.

#theorem("Curvature is tensorial")[
  $R^nabla (X, Y) s$ is $C^oo (M)$-linear separately in $X$, $Y$, and $s$, and skew-symmetric in $(X, Y)$: for all $X, Y in frak(X)(M)$, $s in Gamma(E)$, and $f in C^oo (M)$,
  $
    R^nabla (f X, Y) s &= R^nabla (X, f Y) s = f R^nabla (X, Y) s, \
    R^nabla (X, Y)(f s) &= f R^nabla (X, Y) s, \
    R^nabla (Y, X) s &= -R^nabla (X, Y) s.
  $
  Hence $R^nabla in Omega^2 (M; op("End")(E))$ is a smooth $op("End")(E)$-valued $2$-form.
] <dg-thm-curvature-tensorial>

*Proof strategy.* Use the Lie-bracket Leibniz identities $[f X, Y] = f[X, Y] - Y(f) X$ and $[X, Y](f) = X(Y f) - Y(X f)$ (@dg-def-lie-bracket) to cancel every first- and second-order derivative of $f in C^oo (M)$.

#proof[
  Skew-symmetry $R^nabla (Y, X) s = -R^nabla (X, Y) s$ is immediate from $[Y, X] = -[X, Y]$. For $C^oo (M)$-linearity in $X$, substitute $f X$ for $X$ and expand:
  $
    R^nabla (f X, Y) s &= nabla_(f X) nabla_Y s - nabla_Y (f nabla_X s) - nabla_([f X, Y]) s \
      &= f nabla_X nabla_Y s - (Y(f) nabla_X s + f nabla_Y nabla_X s) - f nabla_([X, Y]) s + Y(f) nabla_X s \
      &= f R^nabla (X, Y) s.
  $
  By skew-symmetry, $R^nabla$ is $C^oo (M)$-linear in $Y$ as well. For $s$, expand $nabla_Y (f s) = Y(f) s + f nabla_Y s$ and apply $nabla_X$:
  $
    nabla_X nabla_Y (f s) = X(Y f) s + Y(f) nabla_X s + X(f) nabla_Y s + f nabla_X nabla_Y s.
  $
  Subtracting the swapped expression $nabla_Y nabla_X (f s)$ cancels the first-order cross terms $Y(f) nabla_X s + X(f) nabla_Y s$:
  $
    (nabla_X nabla_Y - nabla_Y nabla_X)(f s) = (X(Y f) - Y(X f)) s + f (nabla_X nabla_Y s - nabla_Y nabla_X s).
  $
  Subtracting $nabla_([X, Y])(f s) = [X, Y](f) s + f nabla_([X, Y]) s$ cancels $[X, Y](f) s$ by @dg-def-lie-bracket, leaving $f R^nabla (X, Y) s$.
]

In a local frame $e = (e_1, ..., e_r)$ with local connection matrix $A = (A^a_b)$, let us derive the matrix $F = (F^a_b)$ of $R^nabla (X, Y)$ directly. Substituting $nabla_Y e_b = sum_c A^c_b (Y) e_c$ into $R^nabla (X, Y) e_b = nabla_X nabla_Y e_b - nabla_Y nabla_X e_b - nabla_([X, Y]) e_b$ and applying the Leibniz rule gives
$
  R^nabla (X, Y) e_b &= sum_a (X(A^a_b (Y)) - Y(A^a_b (X)) - A^a_b ([X, Y])) e_a \
    &quad + sum_(a, c) (A^a_c (X) A^c_b (Y) - A^a_c (Y) A^c_b (X)) e_a.
$
The first sum equals $(dif A^a_b)(X, Y)$: indeed, on any coordinate $1$-form $alpha = f dif x^k$, writing $X = sum_i X^i partial_i$ and $Y = sum_j Y^j partial_j$ shows
$
  X(f Y^k) - Y(f X^k) - f (X(Y^k) - Y(X^k)) &= (X f) Y^k - (Y f) X^k \
    &= (dif f and dif x^k)(X, Y) = dif alpha(X, Y).
$
Writing $(A and B)^a_b = sum_c A^a_c and B^c_b$ for the matrix wedge product of matrix-valued forms, the quadratic sum equals $(A and A)^a_b (X, Y) = (A(X) A(Y) - A(Y) A(X))^a_b$. Hence the curvature matrix satisfies the Cartan structure equation
$ F = dif A + A and A. $
Crucially, for rank $r = 1$ (a line bundle), $A$ is scalar-valued so $A and A = 0$ and $F = dif A$; for rank $r >= 2$, $A(X)$ and $A(Y)$ are $r times r$ matrices that need not commute, so $A and A$ can be nonzero even when $A$ has constant coefficients!

#example("Non-abelian curvature from constant matrices")[
  On the trivial rank-$2$ bundle $RR^2 times RR^2$, take the constant-coefficient matrix $1$-form $A = J_1 dif x + J_2 dif y$, where $J_1 = mat(0, -1; 1, 0)$ and $J_2 = mat(1, 0; 0, -1)$ do not commute. Here $dif A = 0$, yet
  $
    F = A and A = (J_1 J_2 - J_2 J_1) dif x and dif y = mat(0, 2; 2, 0) dif x and dif y != 0.
  $
  Thus a connection with constant coefficients in a frame need not be flat when the bundle has rank $r >= 2$.
] <dg-ex-nonabelian-curvature>

Notice also that under a frame change $e' = e g$, curvature transforms tensorially by $F' = g^(-1) F g$, and satisfies a fundamental differential conservation law.

#proposition("The local curvature and Bianchi identity")[
  If $F = dif A + A and A$ is the local curvature $2$-form of a connection $nabla$, then
  $
    dif F + A and F - F and A = 0.
  $
  Equivalently, the covariant exterior derivative of curvature vanishes: $dif_A F = 0$.
] <dg-prop-bianchi>

#proof[
  By the graded Leibniz rule (@dg-thm-exterior-calculus) applied entrywise to the matrix product of $1$-forms, $dif(A and A) = dif A and A - A and dif A$ (since entries of $A$ have degree $1$, giving $(-1)^1 = -1$). Using $dif^2 A = 0$ gives
  $
    dif F = dif(dif A + A and A) = dif A and A - A and dif A.
  $
  Substituting $dif A = F - A and A$ and using associativity of matrix multiplication and wedge products ($A and (A and A) = (A and A) and A$) yields
  $
    dif F = (F - A and A) and A - A and (F - A and A) = F and A - A and F,
  $
  which rearranges directly to $dif F + A and F - F and A = 0$.
]

#remark("Why the quadratic commutator in Bianchi matters")[
  For a line bundle ($r = 1$), $F = dif A$ and the Bianchi identity reduces trivially to $dif^2 A = 0$. For rank $r >= 2$, $dif F$ alone need not vanish; only the covariant exterior derivative $dif_A F = dif F + A and F - F and A$ vanishes, foreshadowing the differential second Bianchi identity of Riemannian curvature in Chapter 6.
] <dg-rem-bianchi-role>

== Parallel transport <dg-ch03-sec-transport>

Although fibers $E_p$ and $E_q$ have no built-in identification, a connection lets us carry a vector along any piecewise $C^1$ curve $gamma : [a, b] -> M$. On each $C^1$ piece, for a vector field $V(t) = sum_a v^a (t) e_a (gamma(t))$ along $gamma$, the *covariant derivative along $gamma$* is
$ D_t V = nabla_(dot(gamma)) V = sum_a (dot(v)^a (t) + sum_b A^a_b (dot(gamma)(t)) v^b (t)) e_a (gamma(t)), $
which transforms tensorially under frame changes $v = g v'$ by @dg-prop-gauge-law.

#definition("Parallel transport along a path")[
  A continuous section $V$ along a piecewise $C^1$ curve $gamma : [a, b] -> M$ is *parallel* along $gamma$ when it is $C^1$ on each piece and its covariant derivative vanishes there:
  $
    V "is parallel along" gamma quad <=> quad D_t V(t) = 0 "on each" C^1 "piece".
  $
  At each break point, the values from the adjacent pieces must agree; no two-sided derivative is required there.
  Given an initial vector $v_0 in E_(gamma(a))$, the *parallel transport* of $v_0$ along $gamma$ is the unique parallel section $V$ along $gamma$ with $V(a) = v_0$:
  $
    forall v_0 in E_(gamma(a)), exists! V "parallel along" gamma, quad V(a) = v_0,
  $
  defining the *parallel-transport map* $P_gamma : E_(gamma(a)) -> E_(gamma(b))$ by $P_gamma (v_0) = V(b)$.
] <dg-def-parallel-transport>

#proposition("Existence, linearity, and path composition of parallel transport")[
  For every piecewise $C^1$ curve $gamma : [a, b] -> M$ and connection $nabla$, $P_gamma : E_(gamma(a)) -> E_(gamma(b))$ is a well-defined linear isomorphism satisfying $P_(gamma_2 * gamma_1) = P_(gamma_2) compose P_(gamma_1)$ and $P_(overline(gamma)) = P_gamma^(-1)$ for path concatenation and reversal.
] <dg-prop-transport-linear>

*Proof strategy.* Cover the compact curve image $gamma([a, b])$ by finitely many trivializing charts, solve the linear homogeneous ODE $dot(v) + A(dot(gamma)) v = 0$ on each subinterval via Part VIII Picard--Lindel#("\u{00F6}")f, and glue sequentially.

#proof[
  Cover the compact image $gamma([a, b])$ by finitely many trivializing neighborhoods and subdivide $[a, b]$ at the breaks and further so that each subarc lies in one trivialization. On each subinterval, $D_t V = 0$ is the homogeneous linear ODE $dot(v) + A_(gamma(t))(dot(gamma)(t)) v = 0$ with continuous coefficients (using one-sided derivatives at the endpoints). By linear ODE existence and uniqueness (#part-ref(<de-ode-picard-lindelof>, [Part VIII]), with continuation on a compact subinterval), each solution extends across the subinterval and depends linearly on the initial value. Use the final value on one piece as the initial value on the next to obtain a unique continuous, piecewise $C^1$ parallel section. Reversing the parameter $t |-> a + b - t$ gives $P_gamma^(-1)$, and uniqueness on concatenated pieces gives $P_(gamma_2 * gamma_1) = P_(gamma_2) compose P_(gamma_1)$.
]

Notice the crucial contrast with coverings in Part V: parallel transport depends on the path $gamma$ itself, not merely on its homotopy class! Only when curvature $F$ vanishes identically is parallel transport locally path-independent---and even then, nontrivial loops can produce global *holonomy*.

#example("A connection on the trivial line")[
  On $RR^2$ with the trivial line bundle $RR^2 times RR$, choose $A = x dif y$. For the constant section
  $s = 1$, $nabla s = A$; its curvature is $F = dif A = dif x and dif y$, since $A and A = 0$ for a scalar
  $1$-form. For $a, b > 0$, around the positively oriented boundary of the rectangle $[0, a] times [0, b]$, solving $dot(v) + A(dot(gamma)) v = 0$ gives $v(t) = v(0) exp(-integral_0^t A(dot(gamma)(u)) dif u)$, so parallel transport around the closed loop multiplies by
  $
    exp(-integral.cont A) = exp(-integral_([0, a] times [0, b]) dif x and dif y) = exp(-a b) != 1
  $
  because only the right edge $x = a$, traversed upward, contributes to $integral.cont x dif y$. Its contribution is $a b$, equal to the integral of the curvature over the rectangle.
] <dg-ex-line-connection>

#example("Flatness does not trivialize global holonomy")[
  Return to the flat connection on the M#("\u{00F6}")bius line bundle $L -> S^1$ (@dg-ex-mobius-connection), where $A = 0$ in both local charts so $F = 0$. On a contractible arc, parallel transport is path-independent and is the identity in a parallel frame. Transporting $v_0 = 1$ once around the full circle $S^1$, however, keeps the local coordinate constant on $U_1$, flips sign across $I_pi$ via $g_(1 2) = -1$ into $U_2$, and returns to $I_0$ with value $-1$: the holonomy around $S^1$ is $-1$ despite $F = 0$ everywhere.
] <dg-ex-mobius-holonomy>

Connections resolve the impossibility of differentiating sections across distinct fibers of a vector bundle: every bundle admits connections via partitions of unity, any two connections differ by an endomorphism-valued $1$-form, parallel transport solves a linear ODE along curves, and curvature $R^nabla$ measures both the noncommutativity of covariant derivatives and the local holonomy around loops.

#key-idea[
  A *connection* $nabla : frak(X)(M) times Gamma(E) -> Gamma(E)$ supplies the extra data needed to differentiate sections of a vector bundle and define *parallel transport* along paths. Its local $1$-form $A$ transforms inhomogeneously ($A' = g^(-1) A g + g^(-1) dif g$), whereas its *curvature* $F = dif A + A and A in Omega^2 (M; op("End")(E))$ is strictly tensorial and obeys the Bianchi identity $dif_A F = 0$. Connections are generally nonunique; Chapter 5 shows that equipping $T M$ with a Riemannian metric singles out one canonical connection.
]

== Exercises <dg-ch03-sec-exercises>

#exercise("Changing frame")[
  For a line bundle, a change of frame by a nowhere-zero function $g$ changes
  the local connection form from $A$ to $A + g^(-1) dif g$. Verify that $dif A$ is
  unchanged and explain why this is compatible with curvature being an
  endomorphism-valued tensor.
] <dg-exer-frame>

#exercise("Connection on a trivial bundle")[
  On $RR^2 times RR^2$, let $A = op("diag")(x dif y, 0)$. Compute $F = dif A + A and A$. For a path
  $gamma(t) = (t, t^2)$, $0 <= t <= 1$, solve the parallel-transport ODE for initial vector
  $(u_0, v_0)$.
] <dg-exer-trivial-connection>

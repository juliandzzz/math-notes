#import "/notes/common/template.typ": definition, theorem, lemma, proposition, corollary, example, exercise, proof, proof-sketch, remark, recall, reference-note

= Geometric mechanics and gauge geometry <dg-extE>

Extended Note C (@dg-extC-def-symplectic) uses the cotangent convention from
@dg-extC-ex-cotangent:
$
  omega = sum_i dif q^i and dif p_i.
$
This symplectic form pairs smooth functions with Hamiltonian vector fields,
Poisson brackets, and
symplectic quotients by Hamiltonian symmetry groups. A principal connection
(@dg-extC-def-principal) induces covariant derivatives on associated vector
bundles, holonomy around loops, and closed Chern--Weil forms whose de Rham
classes are independent of the connection.

== Hamiltonian vector fields and Poisson brackets <dg-extE-sec-hamiltonian>

#definition("Hamiltonian vector field")[
  Let $(M, omega)$ be a smooth symplectic manifold and $H in C^oo (M)$. The Hamiltonian
  vector field $X_H$ is the unique smooth vector field satisfying
  $ i_(X_H) omega = dif H. $
  The associated local flow is the Hamiltonian flow of $H$.
]
<dg-extE-def-hamiltonian>

Nondegeneracy makes the bundle map $T M -> T^* M$, $v |-> i_v omega$, a fiberwise
isomorphism. Its inverse is smooth, so every globally defined smooth $H$
determines a unique globally defined smooth $X_H$; no compactness assumption is
needed for this vector field to exist. The ordinary ODE existence theorem gives
its flow for a short time near every initial point, but a solution need not
exist for all real time. A smooth vector field on compact $M$ is complete; more
generally, it suffices that each trajectory remain in a compact subset of $M$.
For example, a proper $H$ has compact level sets, so conservation of $H$ below
implies completeness of $X_H$.

In a Darboux chart with symplectic form
$
  omega = sum_i dif q^i and dif p_i,
$
write
$ X_H = sum_i (a^i partial_(q^i) + b_i partial_(p_i)). $
Since the contraction is
$
  i_(X_H) omega = sum_i (a^i dif p_i - b_i dif q^i),
$
comparison with $dif H$ gives
$a^i = (partial H)/(partial p_i)$ and $b_i = - (partial H)/(partial q^i)$. Thus
$ X_H = sum_i ((partial H)/(partial p_i) partial_(q^i) - (partial H)/(partial q^i) partial_(p_i)), $
and an integral curve obeys
$ dot(q)^i = (partial H)/(partial p_i) quad "and" quad dot(p)_i = - (partial H)/(partial q^i). $
These signs follow from the stated contraction convention; they are not independent choices.

#proposition("Hamiltonian conservation")[
  Along every integral curve of $X_H$, the Hamiltonian is constant. Moreover,
  the local flow of $X_H$ preserves $omega$ wherever it is defined.
] <dg-extE-prop-conservation>

#proof[
  The energy derivative is
  $ dif H(X_H) = (i_(X_H) omega)(X_H) = omega(X_H, X_H) = 0, $
  since $omega$ is alternating. Hence
  $H$ is constant along each solution. For the flow, Cartan's formula gives
  $ cal(L)_(X_H) omega = dif(i_(X_H) omega) + i_(X_H) dif omega = dif(dif H) = 0. $
  The derivative of the pulled-back
  form along the flow is its pullback of this Lie derivative, so the flow
  preserves $omega$.
]

#example("A particle in a potential")[
  On $T^* RR^n$, take $H(q,p) = |p|^2 / (2m) + V(q)$ with $m > 0$ and smooth $V$. The
  canonical equations are $dot(q) = p/m$ and $dot(p) = -nabla V(q)$. In particular,
  
  $ (dif H)/(dif t) = (p/m) dot (-nabla V) + (nabla V) dot (p/m) = 0. $
  A global solution is not automatic for an
  arbitrary potential on this noncompact phase space; the compact-level
  criterion above is one sufficient condition.
] <dg-extE-ex-particle>

#definition("Poisson bracket")[
  For $f,g in C^oo (M)$, define ${f,g} = X_g (f)$. In Darboux coordinates this is
  
  $ {f,g} = sum_i ((partial f)/(partial q^i) (partial g)/(partial p_i) - (partial f)/(partial p_i) (partial g)/(partial q^i)). $
  Thus an observable $f$ evolves under $H$ by $dot(f) = X_H (f) = {f, H}$.
]
<dg-extE-def-poisson>

The coordinate expression fixes the bracket's sign: for example,
${q^i, p_j} = delta^i_j$, while the Hamilton equations are
$dot(q)^i = {q^i, H}$ and $dot(p)_i = {p_i, H}$. Skew-symmetry and the derivation
rule in each argument follow from alternation and nondegeneracy of $omega$ alone;
closedness $dif omega = 0$ adds the Jacobi identity, making $C^oo (M)$ a Lie
algebra.

#theorem("Jacobi identity from symplecticity")[
  The bracket above satisfies
  
  $ {f,{g,h}} + {g,{h,f}} + {h,{f,g}} = 0 $
  for all smooth $f, g, h$.
]
<dg-extE-thm-jacobi>

#proof[
  First, $dif f(X_g) = omega(X_f, X_g)$, so skew-symmetry of $omega$ gives
  ${f,g} = -{g,f}$. Cartan's formula and $dif omega = 0$ imply
  $cal(L)_(X_f) omega = 0$. Consequently,
  
  $ i_([X_f, X_g]) omega = cal(L)_(X_f)(i_(X_g) omega) - i_(X_g)(cal(L)_(X_f) omega) = cal(L)_(X_f) dif g = dif(X_f g) = dif({g, f}). $
  By nondegeneracy, $[X_f, X_g] = X_({g,f})$. Apply this identity to $h$:
  
  $ [X_f, X_g] h = {{h,g}, f} - {{h,f}, g} = {h, {g,f}}. $
  Replacing each reversed
  pair by its negative and using ${g,f} = -{f,g}$ yields
  $ {f,{g,h}} + {g,{h,f}} + {h,{f,g}} = 0. $
  The use of $dif omega = 0$ is essential: it is what makes each $X_f$ preserve $omega$.
]

#remark("Constants and symmetries")[
  A function $C$ is a Casimir if ${f, C} = 0$ for every $f$; on a symplectic
  manifold this forces $dif C = 0$, so $C$ is locally constant. If a Hamiltonian is
  invariant under a flow generated by a function $K$, then
  $dif H(X_K) = {H, K} = -{K, H} = 0$, and $K$ is conserved along the $H$-flow. The
  Poisson bracket is coordinate independent because it is defined by $omega$, not
  by the displayed Darboux formula.
]

== Moment maps and symplectic reduction <dg-extE-sec-reduction>

#definition("Hamiltonian group action and moment map")[
  Let a Lie group $G$ act smoothly on the left on $(M, omega)$ by symplectomorphisms.
  For $xi in frak(g)$, set $xi_M (x) = (dif / (dif t))|_(t=0) exp(t xi) dot x$. An equivariant moment map is
  a smooth map $mu : M -> frak(g)^*$ such that
  $ forall xi in frak(g), \
    i_(xi_M) omega = dif mu_xi. $
  Here $mu_xi (x) = lr(chevron.l  mu(x), xi  chevron.r)$, and
  $mu(g dot x) = op("Ad")^*_g mu(x)$ with
  $
    lr(chevron.l  op("Ad")^*_g alpha, xi  chevron.r) = lr(chevron.l  alpha, op("Ad")_(g^(-1)) xi  chevron.r).
  $
]
<dg-extE-def-moment-map>

A symplectic action need not admit a moment map. Indeed, Cartan's formula shows
that $i_(xi_M) omega$ is closed, but a closed one-form need not be exact; a global
moment map requires compatible global primitives, and equivariance is an
additional condition. We use the left-action and contraction conventions in
the definition throughout.

#example("Angular momentum as a moment map")[
  Let $S^1$ rotate $T^* RR^2$ by its cotangent lift, with coordinates
  $(x, y, p_x, p_y)$ and $omega = dif x and dif p_x + dif y and dif p_y$. Its infinitesimal generator is
  
  $ xi_M = -y partial_x + x partial_y - p_y partial_(p_x) + p_x partial_(p_y). $
  Contracting with $omega$ gives
  $ i_(xi_M) omega = p_y dif x - p_x dif y - y dif p_x + x dif p_y = dif J $
  for $J = x p_y - y p_x$. Thus $J$ is the moment map for rotation in this
  normalization.
] <dg-extE-ex-angular-momentum>

#theorem("Regular symplectic reduction")[
  Suppose the moment map is equivariant and $mu_0 in frak(g)^*$ is a regular value
  with nonempty level $C = mu^(-1)(mu_0)$. Let
  $G_(mu_0) = {g in G : op("Ad")^*_g mu_0 = mu_0}$ be its coadjoint stabilizer. If the
  $G_(mu_0)$-action on $C$ is free and proper, then
  $M_(mu_0) = C / G_(mu_0)$ is a smooth manifold and has a unique symplectic form
  $omega_(mu_0)$ satisfying $pi^* omega_(mu_0) = i^* omega$, where $i : C -> M$ is inclusion and
  $pi : C -> M_(mu_0)$ is the quotient map. When $mu_0$ is fixed by all of $G$, the
  stabilizer is $G$ itself and the quotient is $mu^(-1)(mu_0) / G$.
]
<dg-extE-thm-reduction>

#proof[
  Regularity makes $C$ an embedded submanifold with
  $T_x C = ker(dif mu_x)$. The moment-map identity gives
  $T_x C = (frak(g) dot x)^omega$, where $frak(g) dot x = {xi_M (x) : xi in frak(g)}$ and the superscript denotes
  symplectic orthogonal. Invariance of $i^* omega$ under $G_(mu_0)$ and its
  vanishing on orbit directions show that it is a basic two-form, so it
  descends to a unique closed form $omega_(mu_0)$; the free proper action theorem
  supplies the smooth quotient and its principal-bundle submersion.

  To check nondegeneracy, the kernel of $i^* omega$ at $x$ is
  $T_x C inter (T_x C)^omega = T_x C inter (frak(g) dot x)$. A fundamental vector $xi_M (x)$ lies in $T_x C$
  exactly when the derivative of $mu(exp(t xi) dot x) = op("Ad")^*_(exp(t xi)) mu_0$ vanishes,
  namely when $xi in frak(g)_(mu_0)$. Therefore this kernel is precisely the tangent to
  the $G_(mu_0)$-orbit. It becomes zero in the quotient tangent space, proving
  that $omega_(mu_0)$ is nondegenerate.
]

#example("The reduced planar particle")[
  At a nonzero value $J = ell$, the rotation action above is free: the level cannot
  contain the origin $(x,y) = (0,0)$, and a nonzero vector in $RR^2$ has trivial
  stabilizer in $S^1$. The level is regular because
  $dif J = (p_y, -p_x, -y, x)$ vanishes only when all four coordinates vanish, where
  $J = 0$; the action is proper because $S^1$ is compact. Polar cotangent
  coordinates $(r, theta, p_r, J)$ are defined on the cotangent bundle of the punctured plane
  $T^*(RR^2 without {0})$---where the base position $(x, y) != (0, 0)$ (so points
  on the zero section $(p_x, p_y) = (0, 0)$ with $(x, y) != (0, 0)$ are included,
  whereas points over the origin $(x, y) = (0, 0)$ with nonzero momentum are
  excluded). Because $J = x p_y - y p_x = ell != 0$ forces $(x, y) != (0, 0)$, the
  entire level set $J^(-1)(ell)$ lies inside $T^*(RR^2 without {0})$, where
  $
    lambda &= p_x dif x + p_y dif y \
           &= p_r dif r + J dif theta
  $
  so
  $omega = dif r and dif p_r + dif theta and dif J$. Restricting to $J = ell$ and quotienting by rotations leaves
  $omega_ell = dif r and dif p_r$ on $T^* RR_(>0)$. For
  $H = (p_x^2 + p_y^2) / (2m) + V(r)$, the reduced Hamiltonian is
  $H_ell = p_r^2 / (2m) + ell^2 / (2m r^2) + V(r)$: the angular momentum becomes the familiar
  centrifugal potential.
] <dg-extE-ex-reduced-particle>

#reference-note[
  For Hamiltonian group actions, moment maps, and symplectic reduction, see
  Ana Cannas da Silva, *Lectures on Symplectic Geometry*, the chapters on
  Hamiltonian group actions and reduction, and Marsden--Ratiu,
  *Introduction to Mechanics and Symmetry*, 2nd ed., the treatment of momentum
  maps and reduced spaces. The smoothness of a free proper quotient is the
  standard free-proper-action theorem; see Lee, *Introduction to Smooth
  Manifolds*, the sections on Lie group actions and quotient manifolds. The
  regular-value hypothesis is what makes the level a submanifold; without
  freeness or regularity the quotient can be singular and needs a separate
  stratified theory.
]

== Principal and associated vector bundles <dg-extE-sec-principal>

A principal connection (@dg-extC-def-principal) is a global $frak(g)$-valued
one-form on the total space $P$, whereas local gauge potentials are its
pullbacks to open subsets of $M$ along local sections. Let $P -> M$ be a
smooth right principal $G$-bundle. For $xi in frak(g)$, write
$xi_P (p) = (dif / (dif t))|_(t=0) p dot exp(t xi)$ for the fundamental vertical vector.

#definition("Principal connection and horizontal distribution")[
  A principal connection on $P$ is a global one-form $A in Omega^1(P; frak(g))$ satisfying
  $R_g^* A = op("Ad")_(g^(-1)) A$ and $A(xi_P) = xi$. Its horizontal distribution is
  $H = ker A$; the reproduction property gives the splitting
  $T_p P = H_p plus.o ker(dif pi_p)$ at each $p$.
]
<dg-extE-def-principal-connection>

#recall("Local gauge transformation of connection forms")[
  By @dg-prop-gauge-law and @dg-rem-connection-not-tensor, under a change of local vector-bundle frame by $g$, the local connection $1$-form transforms inhomogeneously by $A' = g^(-1) A g + g^(-1) dif g$, so it is not a tensor.
]

Here $A$ lives on $P$, not on the base $M$; a local section $s : U -> P$ pulls it back to the local gauge potential $a = s^* A in Omega^1 (U; frak(g))$. Under a change of section $s' = s dot g$ ($g : U -> G$), the principal connection transforms by the adjoint-valued gauge law $a' = op("Ad")_(g^(-1)) a + g^(-1) dif g$ (reducing to @dg-prop-gauge-law for matrix groups, and via $rho_*$ on associated vector bundles below). Thus local connection forms are gauge-dependent representatives of one global $A$, and on a nontrivial principal bundle there need not be a single global one-form on $M$ representing it.

#definition("Associated vector bundle and induced derivative")[
  For a representation $rho : G -> op("GL")(V)$, the associated vector bundle is
  $E = P times_rho V$, the quotient of $P times V$ by
  $(p dot g, v) tilde (p, rho(g) v)$. The principal connection induces parallel transport and
  a covariant derivative on sections of $E$.
]
<dg-extE-def-associated>

In the local frame from $s$, the induced derivative is
$nabla = dif + rho_*(a)$. If the section changes to $s' = s dot g$, its coordinate column changes
to $v' = rho(g^(-1)) v$, and the transformed local formula gives
$nabla' v' = rho(g^(-1)) nabla v$. Squaring the local derivative gives the associated
curvature $R^nabla = rho_*(F_a)$. This is why the covariant derivative and its curvature
are global even though their local coefficient forms are not. For the adjoint
representation, the associated bundle is $op("ad")(P) = P times_op("Ad") frak(g)$; the principal
curvature descends to an element of $Omega^2(M; op("ad")(P))$, the natural home for
curvature and infinitesimal gauge data.

#definition("Principal curvature and Bianchi identity")[
  The *curvature* of a principal connection $A$ is the global two-form
  $ F_A = dif A + 1 / 2 [A and A] in Omega^2 (P; frak(g)). $
  It is horizontal (vanishing on vertical vectors) and equivariant ($R_g^* F_A = op("Ad")_(g^(-1)) F_A$), and satisfies the global Bianchi identity $dif_A F_A = 0$. Along a local section $s : U -> P$ with $a = s^* A$, pulling back gives $F_a = s^* F_A = dif a + 1 / 2 [a and a]$, which transforms adjointly as $F_(a') = op("Ad")_(g^(-1)) F_a$ under $s' = s dot g$.
] <dg-extE-def-curvature>

#recall("Local curvature, tensoriality, and Bianchi identity")[
  In a vector-bundle frame or matrix representation (where $1 / 2 [a and a] = a and a$), @dg-def-curvature-connection, @dg-thm-curvature-tensorial, and @dg-prop-bianchi already establish the local structure equation, tensorial gauge transformation $F' = g^(-1) F g$, and local covariant Bianchi identity $dif F + a and F - F and a = 0$; the principal-bundle form $F_A$ above is their global horizontal, equivariant counterpart on $P$.
]

#example("An abelian gauge change")[
  On the trivial complex line over $RR^2$, identify $frak(u)(1)$ with $RR$ by
  suppressing the generator $i$; a gauge $e^(i chi)$ then changes the real
  connection form by $a' = a + dif chi$. Set $a = x dif y$ and $chi = x y$. Then
  $F = dif a = dif x and dif y$, while $a' = y dif x + 2x dif y$ and
  $
    dif a' &= dif y and dif x + 2 dif x and dif y \
           &= dif x and dif y \
           &= F,
  $
  The potential changed, but the curvature did
  not. The calculation is the abelian case of conjugation invariance, where
  conjugation is trivial; the connection $a = x dif y$ and its curvature
  $F = dif x and dif y$ also appear in @dg-ex-line-connection (computing loop
  holonomy), while $a' = a + dif chi$ specializes @dg-prop-gauge-law to
  $g = e^(i chi)$ in $op("U")(1)$ (cf. @dg-exer-frame).
] <dg-extE-ex-gauge-change>

== Holonomy and characteristic classes <dg-extE-sec-holonomy-classes>

Given a piecewise smooth path $gamma : [0,1] -> M$ and a starting point $p$ over
$gamma(0)$, the horizontal distribution of $A$ gives a unique horizontal lift
$tilde(gamma)$ with $tilde(gamma)(0) = p$. If $gamma$ is a loop based at $x = pi(p)$, then its endpoint is
$p dot h$ for a unique $h in G$. The resulting subgroup of $G$ is the holonomy group
at $p$; loops homotopic to the constant loop define restricted holonomy.
#recall("Flatness and global holonomy")[
  As shown for vector-bundle parallel transport in @dg-ch03-sec-transport and @dg-ex-mobius-holonomy, flatness ($F_A = 0$) makes horizontal lifting locally path-independent and invariant under endpoint-fixed homotopies (trivializing restricted holonomy, and hence all holonomy when $M$ is simply connected), whereas a flat connection over a base with $pi_1 (M) != 1$ can still have nontrivial global holonomy.
]

In general, the Ambrose--Singer theorem says that the Lie algebra of the holonomy group is generated by parallel translates of curvature values; it is cited below.

#definition("Chern\u{2013}Weil form")[
  Let $P$ be a symmetric $k$-linear $op("Ad")$-invariant form on $frak(g)$, equivalently
  a homogeneous invariant polynomial of degree $k$. Since $F_A$ is horizontal
  and equivariant, $P(F_A, ..., F_A)$ is a basic $2k$-form on
  the principal bundle and therefore descends to a form $P(F_A^k)$ on $M$.
]
<dg-extE-def-chern-weil>

#theorem("Chern\u{2013}Weil closedness")[
  The descended form $P(F_A^k)$ is closed. Its de Rham cohomology class is
  independent of the choice of principal connection $A$.
]
<dg-extE-thm-chern-weil>

#proof[
  Invariance of $P$ makes the covariant exterior derivative on its scalar
  output equal the ordinary exterior derivative. The covariant Leibniz rule
  and Bianchi identity give
  
  $ dif P(F_A^k) = dif_A P(F_A^k) = k P(dif_A F_A, F_A^(k-1)) = 0, $
  proving closedness.

  For independence, join two connections by $A_t = A_0 + t a$, where
  $a = A_1 - A_0$ is horizontal and equivariant on $P$, hence represents an
  element of $Omega^1(M; op("ad")(P))$; let $F_t$ be the curvature of $A_t$.
  Differentiation of $F_t$ gives $partial_t F_t = dif_(A_t) a$. Again by invariance and
  $dif_(A_t) F_t = 0$,
  
  $ partial_t P(F_t^k) = k P(dif_(A_t) a, F_t^(k-1)) = k dif P(a, F_t^(k-1)). $
  Integrating from $0$ to $1$ shows
  $ P(F_1^k) - P(F_0^k) = dif (k integral_0^1 P(a, F_t^(k-1)) dif t), $
  an exact form. Thus the
  cohomology class does not depend on the connection.
]

For a Hermitian complex vector bundle with unitary connection and
skew-Hermitian curvature matrix $F$, the convention
$c(E, nabla) = det(I + (i / (2 pi)) F)$ gives closed representatives of the Chern classes;
in particular $c_1 = (i / (2 pi)) tr(F)$. With the standard integral normalization,
their de Rham classes are the real images of integral characteristic classes.
The Chern character is represented by $tr(exp(i F / (2 pi)))$. These forms are
local curvature expressions, but their cohomology classes are global and do
not vary with the connection.

#reference-note[
  The Ambrose--Singer holonomy theorem and the relation between curvature,
  parallel transport, and holonomy are treated in Kobayashi--Nomizu,
  *Foundations of Differential Geometry*, Vol. I, Ch. II. For Chern--Weil theory,
  including the transgression argument and the relation to characteristic
  classes, see Tu, *Differential Geometry: Connections, Curvature, and
  Characteristic Classes*, the chapters on curvature and characteristic
  classes.
  The local differential-form calculation above proves closedness and
  connection-independence; the identification with normalized integral
  topological classes is the cited Chern--Weil theorem.
]

#exercise("Hamiltonian signs")[
  For $m > 0$, $omega_0 > 0$, and $H(q,p) = p^2 / (2m) + m omega_0^2 q^2 / 2$ on $T^* RR$, compute
  $X_H$, solve for the period of every nonconstant trajectory, and verify directly that
  ${q, p} = 1$ and $dot(q) = {q, H}$ with the convention of this chapter.
] <dg-extE-exercise-hamiltonian>

#exercise("Reduction and the centrifugal term")[
  In the planar rotation example, derive $p_r$ and $J$ from the canonical
  one-form in polar coordinates. For a central potential $V(r)$, compute the
  reduced equations at $J = ell$ and identify the effective potential. Explain
  which step fails at $ell = 0$ if one attempts to use the same free-action
  argument on the entire zero level.
] <dg-extE-exercise-reduction>

#exercise("Holonomy versus curvature")[
  In the worked $op("U")(1)$ example, the unitary line connection has local
  potential $i a$, where $a = x dif y$. Compute parallel transport around the
  positively oriented boundary of a rectangle. Relate the multiplier
  $exp(-i integral.cont a)$ to the integral of the real curvature coefficient
  $F = dif a$. Then apply the gauge transformation $chi = x y$ and verify that
  the loop transport is unchanged.
] <dg-extE-exercise-holonomy>

#exercise("A first Chern\u{2013}Weil calculation")[
  Let $L$ be a Hermitian line bundle with unitary connection of curvature $F$.
  Using $c_1 = (i / (2 pi)) F$, explain why the integral of this form over a closed
  oriented surface is independent of the chosen unitary connection. State
  which part of the proof in the chapter establishes the independence.
] <dg-extE-exercise-chern-weil>

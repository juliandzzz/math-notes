#import "/notes/common/template.typ": definition, theorem, lemma, example, exercise, remark, key-idea, proof, proof-sketch, reference-note

= Oscillatory Integrals and Microlocal Calculus <cha-noteC>

Global Fourier decay measures smoothness over all of $RR^n$ without locating
where singularities sit; microlocal analysis tracks both base point $x$ and
frequency direction $xi$. Pseudodifferential operators cannot create or move
singular covectors, whereas Fourier integral operators transport them along canonical
relations. The Fourier and Sobolev conventions follow Chapters 5--6. All
statements below are local on open subsets of $RR^n$ unless a global hypothesis
is given. Operators in the local calculus are assumed properly supported; the
FIO statements also require nonzero covectors on both sides of the relation.

== Oscillatory integrals and phase geometry

#definition("Symbol estimates")[For $m in RR$ and $0<=delta<rho<=1$, a smooth function $a(x,xi)$ belongs to $S^m_(rho,delta)(RR^n times RR^n)$ if, for every pair of multi-indices $alpha,beta$, there is a constant $C_(alpha,beta)$ such that
$ |partial_x^alpha partial_xi^beta a(x,xi)| <= C_(alpha,beta) (1+|xi|^2)^((m-rho|beta|+delta|alpha|)/2) . $
The class $S^m_(1,0)$ is the standard calculus used below. A classical symbol has, for large $|xi|$, an asymptotic expansion in terms homogeneous in $xi$, of degrees $m,m-1,m-2,...$; its leading homogeneous term is its principal symbol.]

An integral with a rapidly oscillating exponential need not converge as an
ordinary integral. For the nondegenerate phases and smooth symbol amplitudes
used below, its *oscillatory integral* is the distributional limit obtained by
inserting a smooth cutoff $chi(epsilon theta)$, with $chi=1$ near zero, and
letting $epsilon$ decrease to zero. Repeated integration by parts away from the
critical set makes that part convergent and proves independence of the cutoff;
near the critical set the regularized oscillatory factor defines a distribution.
Without a lower bound on $|partial_z phi|$ away from the critical set, the
integration-by-parts operator below gains no decay in $|theta|$.

#lemma("Nonstationary phase by integration by parts")[Let $phi(z,theta;lambda)$ be real and smooth and let $a(z,theta;lambda)$ be smooth with support in a fixed compact set in $z$ locally in the parameter $lambda$. Assume $|partial_z phi|>=c(1+|theta|)$ on the support of $a$ for some $c>0$ and, for all multi-indices $alpha,beta,gamma$, assume there that
$
  partial_z^alpha partial_theta^beta partial_lambda^gamma phi &= O((1+|theta|)^(1-|beta|)), \
  partial_z^alpha partial_theta^beta partial_lambda^gamma a &= O((1+|theta|)^(m-|beta|))
$
for some real $m$, with all bounds locally uniform in $lambda$. Then the $z$-integral of $e^(2 pi i phi) a$ and each of its parameter derivatives decay faster than any power of $|theta|$. Thus the corresponding oscillatory integral over $theta$ is smooth in $lambda$.]

#proof[
For $theta$ large, set
$ L = (partial_z phi dot partial_z)/(2 pi i |partial_z phi|^2) . $
Then $L e^(2 pi i phi)=e^(2 pi i phi)$. Move $L$ repeatedly onto the amplitude by integration by parts. Each application gains a factor comparable to $(1+|theta|)^(-1)$; derivatives of the coefficients obey the same symbol bounds because the gradient is bounded away from zero. After sufficiently many iterations the integral is absolutely convergent, also after any fixed number of parameter derivatives. The cutoff definition therefore gives a smooth contribution there.]

A *nondegenerate phase* $phi(x,y,theta)$, with $x,y in RR^n$ and
$theta in RR^N without {0}$, is real, smooth, positively homogeneous of degree one
in $theta$, and satisfies that the $N$ covectors
$d(partial_(theta_j)phi)$ are linearly independent wherever
$partial_theta phi=0$. The map from the critical set to the cotangent product,
$(x,y,theta) mapsto (x,partial_x phi; y,-partial_y phi)$, is then an immersion;
its local image is the conic Lagrangian relation
$ Lambda_phi = {(x,partial_x phi; y,-partial_y phi): partial_theta phi=0}
 subset T^*RR^n times T^*RR^n . $
The minus sign in the input covector is the kernel convention: the phase
$(x-y) dot xi$ parametrizes the identity relation. This canonical relation is
the geometric record of which input covectors can contribute to each output
covector.

== Fourier integral operators

A *Fourier integral operator* (FIO) is locally an operator whose distribution
kernel has an oscillatory representation
$ K_A (x,y)=integral e^(2 pi i phi(x,y,theta)) a(x,y,theta) dif theta , $
where $phi$ is a nondegenerate phase and $a$ is a symbol amplitude, usually
compactly supported in $(x,y)$. Precisely, on its conic $theta$-support an
amplitude of order $mu$ obeys
$ |partial_(x,y)^alpha partial_theta^beta a(x,y,theta)| <= C_(alpha,beta) (1+|theta|^2)^((mu-|beta|)/2) $
for every pair of multi-indices. Its canonical relation is the associated
$Lambda_phi$; equivalent phase functions describe the same relation. The
amplitude's raw symbol order can change when redundant phase variables are
added, so the invariant operator order below uses the standard H#("\u{00F6}")rmander
half-density convention. For an operator between $n$-dimensional manifolds
represented with $N$ phase variables, an amplitude of symbol order $mu$ has
operator order
$ m=mu+N/2-n/2=mu+(N-n)/2 . $
In particular, for the pseudodifferential phase $(x-y) dot xi$, $N=n$ and
$m=mu$; the mapping and composition theorems below use $m$, not the raw $mu$.

For a kernel distribution define its primed wavefront relation by
$ upright("WF")'(K_A)={(x,xi;y,eta):(x,y;xi,-eta) in upright("WF")(K_A)} . $
For the displayed phase, $upright("WF")'(K_A)$ is contained in $Lambda_phi$; equality may
fail through cancellation of the amplitude.

For the operator statements below, after restricting to the conic microsupport of
the amplitude, require that neither covector of the canonical relation is zero.
Proper support then allows the operators to act on $D'$, and they preserve
$C_c^infinity$.

#theorem("FIO mapping and composition \u{2014} cited")[Suppose $A$ is a properly supported FIO of order $m$ whose canonical relation is the graph of a homogeneous canonical diffeomorphism between conic subsets of the punctured cotangent bundles. With compact localization in the base variables, $A:H^s->H^(s-m)$ for every real $s$ (compactly supported input and local output). For a properly supported FIO with relation $C$ having nonzero covectors on both sides, one has the microlocal inclusion
$ upright("WF")(A u) subset C compose upright("WF")(u) . $
If two such FIOs have canonical relations that compose cleanly with excess $e$ and the projection to the composed relation is proper on the relevant microsupport, their composition is an FIO associated with the composed relation and has order $m_1+m_2+e/2$, in this convention.]

#reference-note[
The mapping, wavefront, and composition statements above are cited rather than
proved here. Without the canonical-graph hypothesis, a general canonical
relation need not preserve the $H^s->H^(s-m)$ mapping scale; in the graph case,
the local $L^2$ estimate reduces to oscillatory integrals evaluated by
stationary phase. See H#("\u{00F6}")rmander, *The Analysis of Linear Partial Differential
Operators IV*, Chapter XXV, for FIOs and their composition, and Chapter XXVI
for propagation; the stationary phase theorem is in Vol. I, #("\u{00A7}")7.7.
]

#example("Translation transports singular covectors")[Fix $v in RR^n$ and $t in RR$. The translation $U_t f(x)=f(x-t v)$ has kernel
$ delta(x-y-t v)=integral_(RR^n) e^(2 pi i (x-y-t v) dot xi) dif xi . $
Its phase gives the canonical graph $(y,eta) mapsto (y+t v,eta)$. Consequently
$ upright("WF")(U_t f)={(y+t v,eta):(y,eta) in upright("WF")(f)} . $
For example, a point singularity initially at $y_0$ is carried to $y_0+t v$;
no frequency direction is lost. Unlike a pseudodifferential operator, $U_t$
shifts base points by $t v$ whenever $t v!=0$, so $upright("WF")(U_t f)$ need
not be contained in $upright("WF")(f)$.]

== Pseudodifferential operators and ellipticity

For $a in S^m_(1,0)$ define the Kohn--Nirenberg quantization, initially on
Schwartz functions, by
$ upright("Op")(a) u(x)=integral_(RR^n) e^(2 pi i (x-y) dot xi) a(x,xi)u(y) dif y dif xi . $
The integral is understood in the oscillatory sense. A cutoff near $x=y$
produces a properly supported operator without changing its local symbol
calculus. These operators are called pseudodifferential operators (PsiDOs).
Their kernels are smooth off the diagonal; on the diagonal the symbol records
the frequency response. A differential operator of order $m$ is a PsiDO whose
symbol is polynomial in $xi$ of degree at most $m$.

#theorem("Basic pseudodifferential calculus \u{2014} cited")[For properly supported classical symbols $a in S^m_(1,0)$ and $b in S^k_(1,0)$, the composition $upright("Op")(a) upright("Op")(b)$ is $upright("Op")(c)$ modulo a smoothing operator, where $c in S^(m+k)_(1,0)$ and
$ c ~ sum_alpha (partial_xi^alpha a partial_x^alpha b)/((2 pi i)^(|alpha|) alpha!) . $
Truncating at $|alpha|<N$ leaves a symbol in $S^(m+k-N)_(1,0)$. Moreover, with compact localization $upright("Op")(a):H^s->H^(s-m)$ for all $s$; in particular an order-zero operator is locally $L^2$ bounded. Its wavefront action is pseudolocal:
$ upright("WF")(upright("Op")(a) u) subset upright("WF")(u) . $]

#reference-note[
The symbolic expansion, Sobolev mapping, and Calder#("\u{00F3}")n--Vaillancourt $L^2$
bound are cited here, not reproved. In the composition formula, the first
term is $a b$ and the first correction is
$ (2 pi i)^(-1) sum_j (partial_(xi_j)a)(partial_(x_j)b) . $
See H#("\u{00F6}")rmander,
*Analysis of Linear Partial Differential Operators III*, Chapters XVIII--XIX;
Taylor, *Pseudodifferential Operators and Nonlinear PDE*, Chapters 1--3.
]

#definition("Ellipticity")[A classical symbol $p in S^m_(1,0)$ is elliptic in a conic neighborhood $Gamma$ of $(x_0,xi_0)$, with $xi_0 != 0$, if for some $c>0$ and all sufficiently large $|xi|$ in that neighborhood,
$ |p(x,xi)| >= c (1+|xi|^2)^(m/2) . $
An operator is elliptic there if its principal symbol satisfies this bound.]

#theorem("Microlocal elliptic regularity from a parametrix")[Let $P$ be a properly supported classical PsiDO of order $m$ on an open set $U subset RR^n$, and suppose its principal symbol is elliptic near $(x_0,xi_0) in T^*U without {0}$. If $u in D'(U)$ and $P u$ is smooth near $x_0$, then $u$ is microlocally smooth at $(x_0,xi_0)$; equivalently, $(x_0,xi_0) not in upright("WF")(u)$.]

#proof[
Shrink to a conic neighborhood of $(x_0,xi_0)$ on which the principal symbol
has the stated lower bound. The elliptic parametrix theorem for the classical
symbol calculus gives a properly supported $Q$ of order $-m$ with
$Q P=I+R$ microlocally there, where $R$ has a smooth kernel there. Choose a
pseudodifferential cutoff $A$ elliptic at $(x_0,xi_0)$ and with microsupport in
a smaller cone. After shrinking once more, the parametrix identity implies
$A(Q P-I)=S$ for a smoothing operator $S$. Thus
$ A u=A Q(P u)-S u . $
Because $P u$ is smooth near $x_0$ and $Q$ is properly supported and
pseudolocal, $A Q(P u)$ is smooth near $x_0$. The operator $S$ maps distributions
to smooth functions locally, so $S u$ is smooth as well. Hence $A u$ is smooth;
by the standard elliptic-cutoff characterization of the wavefront set, $(x_0,xi_0) not in upright("WF")(u)$.
]

The displayed proof reduces regularity to the parametrix identity; it does not
construct the parametrix. That construction recursively inverts the elliptic
principal symbol---where the lower bound $|p|>=c(1+|xi|^2)^(m/2)$ keeps $p^(-1)$
in $S^(-m)_(1,0)$ on the cone---and corrects lower-order errors using the
composition expansion, with the remainder made smoothing.

== Wavefront sets and propagation

#definition("Wavefront set")[For $u in D'(U)$, a nonzero covector $(x_0,xi_0)$ is *not* in $upright("WF")(u)$ if there are $chi in C_c^infinity (U)$, equal to $1$ near $x_0$, and an open cone $Gamma$ containing $xi_0$ such that, for every $N>=0$,
$ sup_(xi in Gamma) (1+|xi|)^N |hat(chi u)(xi)| < infinity . $
The wavefront set is the complement of these regular covectors in $T^*U without {0}$; it is closed and conic in the covariable. Thus $x_0$ is a smooth point of $u$ exactly when no nonzero covector over $x_0$ lies in $upright("WF")(u)$.]

The projection of $upright("WF")(u)$ onto $U$ is the singular support of $u$,
while the fiber over $x_0$ records the directions in which localized Fourier
decay fails. For a PsiDO $P$, pseudolocality gives
$upright("WF")(P u) subset upright("WF")(u)$, and microlocal elliptic regularity
gives the reverse inclusion $upright("WF")(u) subset upright("WF")(P u)$ on the
elliptic set of $P$.

#theorem("Propagation of singularities for real principal type \u{2014} cited")[Let $P$ be a scalar properly supported classical pseudodifferential operator of order $m$ on $U$, with real principal symbol $p$ homogeneous of degree $m$ for large covectors. Assume $d p != 0$ on the characteristic set $p^(-1)(0) subset T^*U without {0}$. If $u in D'(U)$ and $P u in C^infinity (U)$, then
$ upright("WF")(u) subset p^(-1)(0) , $
and $upright("WF")(u)$ is invariant along the integral curves of the Hamilton vector field
$ H_p=sum_j ((partial_(xi_j)p)partial_(x_j)-(partial_(x_j)p)partial_(xi_j)) $
on the characteristic set. In other words, a singularity of a homogeneous
solution may move along a bicharacteristic but cannot begin or end in the
interior of such a curve.]

#reference-note[
The propagation theorem is cited rather than proved here. On the characteristic
set $p^(-1)(0)$, the principal symbol vanishes and no elliptic parametrix
exists; the proof instead uses commutator estimates and a positive-commutator
argument.
For example, the Sobolev-strengthened theorem propagates $H^s$ regularity along
a bicharacteristic when $P u$ is microlocally in $H^(s-m+1)$ there, one derivative
above the natural $H^(s-m)$ mapping level. See H#("\u{00F6}")rmander,
Vol. IV, Chapter XXVI, and Taylor, *Pseudodifferential Operators and Nonlinear
PDE*, the chapters on propagation of singularities.
]

== Basic semiclassical calculus

For $0<h<=1$, the semiclassical quantization is
$ upright("Op")_h (a) u(x)=(2 pi h)^(-n) integral e^((i(x-y) dot xi)/h) a(x,xi;h)u(y) dif y dif xi . $
A uniform symbol family $a_h in S^m_h$ obeys
$ |partial_x^alpha partial_xi^beta a_h (x,xi)| <= C_(alpha,beta)(1+|xi|^2)^((m-|beta|)/2) $
with constants independent of $h$. Unlike the fixed-frequency calculus, the
parameter $h$ keeps oscillations at wavelength comparable to $h$ visible in
the phase-space variables.

#theorem("Semiclassical composition and ellipticity \u{2014} cited")[For uniform symbol families $a_h in S^m_h$ and $b_h in S^k_h$, with the usual compact localization in $x$, their composition has symbol $c_h$ with expansion
$ c_h ~ sum_alpha (h/i)^(|alpha|) ((partial_xi^alpha a)(partial_x^alpha b))/alpha! . $
In particular,
$ c_h = a b + (h/i) sum_j (partial_(xi_j)a)(partial_(x_j)b) + h^2 r_h , $
where $r_h$ is uniformly of order $m+k-2$. An order-zero family with uniformly bounded symbol seminorms is uniformly bounded on $L^2$. If a full classical symbol is bounded away from zero on a compact phase-space region, it has a microlocal inverse there modulo $O(h^infinity)$.]

#reference-note[
These semiclassical estimates are cited rather than proved here. The expansion
is the local calculus behind semiclassical FIO theory; no stationary
phase or WKB construction is repeated here. See Zworski, *Semiclassical
Analysis*, Chapters 4--5, for quantization, composition, $L^2$ bounds, and
elliptic estimates.
]

#example("A semiclassical elliptic multiplier")[The symbol $a(xi)=1+|xi|^2$ quantizes to $1-h^2 Delta$ on $RR^n$, since
$upright("Op")_h (xi_j)=h/i partial_(x_j)$ and the Fourier symbol of $-h^2 Delta$ is
$|xi|^2$. It is uniformly elliptic on every compact subset of $(x,xi)$, so
there is a microlocal inverse with leading symbol $(1+|xi|^2)^(-1)$. The exact
Fourier multiplier inverse is $(1+4 pi^2 h^2|xi|^2)^(-1)$ if the Fourier
transform is written in the Part VII $2 pi$ convention; the apparent difference
is only the rescaling between that convention and the phase $e^(i(x-y)xi/h)$.
]

#key-idea[
The symbol governs frequency response, while the wavefront set localizes
singularities in $(x,xi)$. Elliptic symbols admit microlocal parametrices that
force $upright("WF")(u) subset upright("WF")(P u)$ on the elliptic set, real
principal-type characteristic covectors propagate along Hamilton flows, and FIO
canonical graphs transport covectors across cotangent space. Semiclassical
quantization retains this phase-space calculus while tracking oscillations at
wavelength $h$ explicitly.
]

#heading(level: 2, numbering: none, outlined: false)[Further reading]

For symbol classes, pseudodifferential composition, and elliptic parametrices,
see H#("\u{00F6}")rmander, *The Analysis of Linear Partial Differential Operators III*,
2nd ed., Chapters XVIII--XIX. For oscillatory integrals and FIOs, see Vol. IV,
2nd ed., Chapter XXV; for propagation, Chapter XXVI. H#("\u{00F6}")rmander's Vol. I, #("\u{00A7}")7.7,
is a source for the stationary-phase theorem invoked in FIO estimates. Zworski,
*Semiclassical Analysis*, Chapters 4--5, gives a modern treatment of the basic
semiclassical calculus. The nonstationary-phase integration-by-parts argument
above is included; the stationary-phase theorem, FIO Sobolev bounds, elliptic
parametrix construction, and propagation theorem are not re-proved here.

#exercise("Covectors under translation")[Verify directly from the phase of $U_t$ that its canonical relation is the graph $(y,eta) mapsto (y+t v,eta)$. Use it to determine the wavefront set of $U_t delta_(y_0)$ in $RR^n$.] <cha-noteC-ex-translation>

#exercise("A first composition correction")[For two general symbols $a,b$ in the quantization convention of these notes, identify the first correction to the composition symbol after the product $a b$. Which independence hypotheses on $a$ or $b$ make that correction vanish?] <cha-noteC-ex-composition>

#exercise("Elliptic regularity for a multiplier")[Let $P=1-Delta$ on $RR^n$ and $u in S'(RR^n)$. Use its Fourier symbol and the Sobolev multiplier estimate from Chapter 6 to show that if $P u in H^s$, then $u in H^(s+2)$. Compare this global Fourier argument with the local parametrix proof above.] <cha-noteC-ex-elliptic>

#exercise("Hamilton flow for transport")[Normalize $P = partial_t + v dot partial_x$ on $RR^(1 + n)$ ($v in RR^n$ constant) by $(2 pi i)^(-1)$ so that, in the quantization convention of this chapter with dual variables $(tau, xi)$, $(2 pi i)^(-1) P$ has real principal symbol $p(t, x, tau, xi) = tau + v dot xi$. Compute its Hamilton vector field $H_p = partial_t + v dot partial_x$ and Hamilton flow, verify that the flow agrees with the translation example, and explain why $p$ satisfies the real principal-type condition $d p != 0$ on $p^(-1)(0)$ for every real vector $v in RR^n$, including $v = 0$.] <cha-noteC-ex-hamilton>

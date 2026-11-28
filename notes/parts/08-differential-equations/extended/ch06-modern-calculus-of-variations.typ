#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Direct Methods in the Calculus of Variations and Critical Point Theory <de-extF-title>

Core Chapter 3 derives the Euler--Lagrange equation as a *necessary* condition for a smooth extremum (@de-var-chapter). A functional bounded below on $C^1$ need not attain its infimum there: for $I(u)=integral_(-1)^1 x^2 u'(x)^2 dif x$ with $u(-1)=-1$, $u(1)=1$, an increasingly narrow transition about $0$ drives the infimum to zero, but zero energy forces a constant. Other energies, such as the superlinear elliptic example below, are unbounded below, so nontrivial solutions can be sought at a mountain-pass level rather than by global minimization. Weak topologies of reflexive Sobolev spaces (#part-ref(<co4-unit-functional>, [Part VI Chapter 8]), #part-ref(<cha-c06>, [Part VII Chapter 6])) enter Tonelli's *direct method*; *Palais--Smale theory* gives compactness for critical sequences; and *$Gamma$-convergence* governs stability of minimizers under singular perturbations and homogenization (#note-ref(<p15-note-gspt-homog>, [Part XV Extended Note 2])).

== Coercivity, Weak Lower Semicontinuity, and Tonelli's Direct Method <p8-cv-sec-direct>

#definition("Sequential weak lower semicontinuity and coercivity")[
  Let $X$ be a Banach space and $F : X -> (-infinity, +infinity]$ a functional not identically $+infinity$.
  + $F$ is *sequentially weakly lower semicontinuous* (w.l.s.c.) if whenever $u_n harpoon.rt u$ weakly in $X$,
    $
      F(u) <= liminf_(n -> infinity) F(u_n).
    $
  + $F$ is *coercive* if $F(u) -> +infinity$ whenever $||u||_X -> +infinity$ (equivalently, every sublevel set ${u in X : F(u) <= c}$ is norm-bounded).
] <p8-cv-def-wlsc>

#theorem("Abstract Direct Method of the Calculus of Variations")[
  Let $X$ be a reflexive Banach space, let $K subset.eq X$ be a nonempty sequentially weakly closed subset, and let $F : K -> (-infinity, +infinity]$ be coercive, sequentially weakly lower semicontinuous, and not identically $+infinity$. Then $F$ attains its global minimum on $K$:
  $
    exists u^* in K, quad F(u^*) = inf_(u in K) F(u) > -infinity.
  $
  If in addition $K$ is convex and $F$ is strictly convex as an extended-real functional (its finite domain is convex and strict convexity holds there), then the minimizer $u^*$ is unique.
] <p8-cv-thm-direct-method>

#proof[
  Let $m := inf_(u in K) F(u) < +infinity$, and pick a minimizing sequence $(u_n) subset.eq K$ with $F(u_n) -> m$. Since $F(u_n)$ is bounded above for large $n$ and $F$ is coercive, $(u_n)$ is norm-bounded in $X$. Because $X$ is reflexive, the Eberlein--#("\u{0160}")mulian theorem (#part-ref(<co4-unit-functional>, [Part VI Chapter 8])) extracts a subsequence $u_(n_k) harpoon.rt u^*$ weakly in $X$. Weak closedness of $K$ yields $u^* in K$, and sequential weak lower semicontinuity yields
  $
    m <= F(u^*) <= liminf_(k -> infinity) F(u_(n_k)) = m.
  $
  Thus $F(u^*) = m > -infinity$. If $K$ is convex, $F$ is strictly convex, and $u_1 != u_2$ were two minimizers, then $w = (u_1 + u_2) slash 2 in K$ would satisfy $F(w) < (F(u_1) + F(u_2)) slash 2 = m$, a contradiction.
] <p8-cv-proof-direct-method>

#proposition("Mazur's lemma: convex strongly l.s.c. functionals are weakly l.s.c.")[
  Let $X$ be a Banach space and $F : X -> (-infinity, +infinity]$ a convex functional. Then $F$ is sequentially weakly lower semicontinuous iff $F$ is strongly lower semicontinuous (equivalently, its epigraph is closed).
] <p8-cv-prop-mazur-wlsc>

#proof[
  Weak l.s.c. implies strong l.s.c. Conversely, suppose $F$ is convex and strongly l.s.c., and let $u_n harpoon.rt u$. Write $L := liminf_(n -> infinity) F(u_n)$. If $L=+infinity$ there is nothing to prove. For any real $a>L$, pass to a subsequence with every term in the sublevel ${F<=a}$. By Mazur's lemma, there are finite convex combinations $w_m$ of successive tails of this subsequence with $w_m->u$ strongly. Convexity gives $F(w_m)<=a$, so strong l.s.c. gives $F(u)<=a$. Taking the infimum over real $a>L$ proves the inequality, including the case $L=-infinity$ (which therefore cannot occur here).
] <p8-cv-proof-mazur-wlsc>

#corollary("Tonelli's existence theorem for convex integral functionals")[
  Let $Omega subset.eq RR^d$ be a bounded open domain, $1 < p < infinity$, $g in W^(1, p)(Omega)$, and $L : Omega times RR times RR^d -> RR$ a Carath#("\u{00E9}")odory integrand such that:
  + *(Convexity in the gradient)* $xi |-> L(x, z, xi)$ is convex for a.e. $x in Omega$ and all $z in RR$;
  + *($p$-coercivity)* $L(x, z, xi) >= alpha |xi|^p - beta$ for constants $alpha > 0$, $beta >= 0$;
  + *(Finite competitor)* There is $u_0 in K=g+W_0^(1,p)(Omega)$ with $integral_Omega L(x,u_0,nabla u_0) dif x<+infinity$.
  Then $I(u) := integral_Omega L(x, u(x), nabla u(x)) dif x$ attains a finite minimum on $K$.
] <p8-cv-cor-tonelli>

#proof-sketch[The affine class is sequentially weakly closed; Poincar#("\u{00E9}")'s inequality for $u-g$ and the lower bound on $L$ give coercivity on $K$. For a weakly convergent sequence in $K$, compactness of $W_0^(1,p)(Omega)$ in $L^p(Omega)$ gives strong convergence of the displacements. The convex-gradient lower semicontinuity theorem for Carath#("\u{00E9}")odory integrands applies with strong displacement convergence and weak gradient convergence, using the nonnegative integrand $L+beta$. Thus $I$ is sequentially weakly l.s.c., and the finite competitor makes the abstract direct method applicable.]

#remark("Vector-valued integrands and Morrey quasiconvexity")[
  In the autonomous, finite $p$-growth setting, let $L : RR^(m times d) -> [0,infinity)$ be continuous with $L(A)<=C(1+|A|^p)$, where $1<p<infinity$. The standard Morrey quasiconvexity theorem characterizes weak lower semicontinuity of $u |-> integral_Omega L(nabla u) dif x$ on $W^(1,p)(Omega;RR^m)$ by the inequality $L(A) <= (1 slash |B|) integral_B L(A + nabla phi(y)) dif y$ for all $A$ and $phi in C_c^infinity(B; RR^m)$, for a unit cube $B$. Polyconvexity, meaning convex dependence on the array of all minors of $A$, is a tractable sufficient condition for quasiconvexity.

  With displacement dependence, quasiconvexity in the gradient alone is not enough without suitable growth and integrability hypotheses. For example, in dimension three, $L(z,xi)=-|z|^6$ is constant in $xi$, but the nonzero bumps $u_n(x)=n^(1/2) phi(n (x-x_0))$ with $phi in C_c^infinity(RR^3)$ and $x_0 in Omega$ tend weakly to zero in $H_0^1(Omega)$ and have the same strictly negative energy for all large $n$.
] <p8-cv-rem-quasiconvex>

== Palais--Smale Compactness and the Mountain Pass Theorem <p8-cv-sec-minimax>

When $F in C^1 (X, RR)$ is unbounded below, we seek *critical points* ($F'(u) = 0$) via topological minimax principles. Because closed bounded sets in infinite-dimensional $X$ are not norm-compact, critical sequences need an explicit compactness axiom.

#definition("Palais\u{2013}Smale condition")[
  A functional $F in C^1 (X, RR)$ on a Banach space $X$ satisfies the *Palais--Smale condition at level $c in RR$*, written $(op("PS"))_c$, if every sequence $(u_n) subset.eq X$ satisfying
  $
    F(u_n) -> c quad "and" quad ||F'(u_n)||_(X^*) -> 0
  $
  admits a strongly convergent subsequence in $X$.
] <p8-cv-def-ps>

#theorem("Ambrosetti\u{2013}Rabinowitz Mountain Pass Theorem")[
  Let $X$ be a Banach space and $F in C^1 (X, RR)$ with $F(0) = 0$. Suppose there exist $r > 0$, $alpha > 0$, and $e in X$ with $||e|| > r$ such that:
  + *(Mountain ring)* $F(u) >= alpha > 0$ for all $u in X$ with $||u|| = r$;
  + *(Valley beyond the ring)* $F(e) <= 0$.
  Define the minimax level over continuous paths connecting $0$ to $e$:
  $
    Gamma := {gamma in C([0, 1], X) : gamma(0) = 0, gamma(1) = e}, #h(1.5em) c := inf_(gamma in Gamma) max_(t in [0, 1]) F(gamma(t)).
  $
  Then $c >= alpha > 0$, and if $F$ satisfies $(op("PS"))_c$, then $c$ is a critical value of $F$: there exists $u^* in X$ with $F(u^*) = c$ and $F'(u^*) = 0$.
] <p8-cv-thm-mountain-pass>

#proof-sketch[
  Every $gamma in Gamma$ starts inside $B(0, r)$ and ends outside $overline(B(0, r))$, so by connectedness of $[0, 1]$ it meets the sphere $partial B(0, r)$ at some $t_gamma$, giving $max_t F(gamma(t)) >= F(gamma(t_gamma)) >= alpha$ and hence $c >= alpha$.
  If $c$ were not a critical value, the $(op("PS"))_c$ condition would yield $delta > 0$ and $epsilon in (0, alpha slash 2)$ such that $||F'(u)||_(X^*) >= delta$ whenever $|F(u) - c| <= 2 epsilon$. Constructing a pseudo-gradient vector field for $F$ and integrating its downward flow produces a continuous deformation $eta : [0, 1] times X -> X$ (the *Deformation Lemma*) that fixes the sublevel ${F <= c - 2 epsilon}$ (hence fixes $0$ and $e$) while pushing ${F <= c + epsilon}$ strictly inside ${F <= c - epsilon}$. Choosing $gamma in Gamma$ with $max_t F(gamma(t)) <= c + epsilon$ then gives $tilde(gamma)(t) := eta(1, gamma(t)) in Gamma$ with $max_t F(tilde(gamma)(t)) <= c - epsilon < c$, contradicting the definition of $c$.
] <p8-cv-proof-mountain-pass>

#example("Nontrivial solution of a superlinear elliptic PDE")[
  On a bounded smooth domain $Omega subset.eq RR^d$ ($d >= 3$), consider $-Delta u = |u|^(p - 2) u$ in $Omega$, $u = 0$ on $partial Omega$, for a subcritical exponent $2 < p < 2^* = 2 d slash (d - 2)$. Its Euler--Lagrange energy on $X = H_0^1 (Omega)$ is
  $
    F(u) = 1 / 2 integral_Omega |nabla u|^2 dif x - 1 / p integral_Omega |u|^p dif x.
  $
  Use the norm $||u||=||nabla u||_2$ on $X$. For fixed $u != 0$, $F(t u)=(t^2 slash 2)||u||^2-(t^p slash p)||u||_(L^p)^p -> -infinity$ as $t -> +infinity$. The Sobolev bound $H_0^1(Omega) arrow.r.hook L^p(Omega)$ (#part-ref(<cha-c06>, [Part VII Chapter 6])) gives $F(u)>=(1 slash 2)||u||^2-C||u||^p$, hence the positive small sphere required by the theorem.

  A Palais--Smale sequence $(u_j)$ is bounded because $p F(u_j)-F'(u_j)[u_j]=(p slash 2-1)||u_j||^2$ and $||F'(u_j)||_(X^*) -> 0$. Along a subsequence $u_j harpoon.rt u$ in $X$ and $u_j->u$ in $L^p(Omega)$ by Rellich--Kondrachov. Testing $F'(u_j)$ against $u_j-u$, the nonlinear term tends to zero by H#("\u{00F6}")lder's inequality, so $integral_Omega nabla u_j dot.c nabla(u_j-u) dif x -> 0$. Subtracting the term with $nabla u$, which tends to zero by weak convergence, gives $||u_j-u||->0$. Thus @p8-cv-thm-mountain-pass gives a nontrivial weak solution.
] <p8-cv-ex-semilinear>

== $Gamma$-Convergence and Stability of Minimizers <p8-cv-sec-gamma>

Pointwise convergence of functionals $F_n (u) -> F(u)$ does *not* guarantee convergence of minimizers (rapidly oscillating energies can relax to a lower effective energy). De Giorgi's *$Gamma$-convergence* guarantees that cluster points of almost-minimizers minimize the limiting energy; to obtain cluster points one needs a separate compactness bound.

#definition([$Gamma$-convergence on a metric space])[
  Let $(X, d)$ be a metric space and $F_n, F : X -> [-infinity, +infinity]$. We say that $F_n$ *$Gamma$-converges* to $F$ ($F_n attach(arrow.r, t: Gamma) F$) if for every $u in X$:
  + *(Liminf inequality)* For every sequence $u_n -> u$ in $X$, $F(u) <= liminf_(n -> infinity) F_n (u_n)$;
  + *(Recovery sequence / limsup inequality)* There exists a sequence $overline(u)_n -> u$ in $X$ such that $limsup_(n -> infinity) F_n (overline(u)_n) <= F(u)$.
] <p8-cv-def-gamma>

#theorem([Fundamental theorem of $Gamma$-convergence])[
  Suppose $F_n attach(arrow.r, t: Gamma) F$ on a metric space $(X, d)$, and let $(u_n)$ be a sequence of almost-minimizers: $F_n (u_n) <= inf_X F_n + epsilon_n$ with $epsilon_n -> 0^+$. If $(u_n)$ is precompact in $X$, as is often ensured by equi-coercivity, then:
  + Every cluster point $u^*$ of $(u_n)$ is a global minimizer of $F$ on $X$;
  + The minimum values converge: $lim_(n -> infinity) inf_X F_n = min_X F$;
  + If $F$ has a unique minimizer $u^*$, then the entire sequence converges: $u_n -> u^*$.
] <p8-cv-thm-gamma-fundamental>

#proof[
  Let $u_(n_k) -> u^*$ be any convergent subsequence. The liminf inequality applies along this subsequence by filling the other indices with $u^*$. For arbitrary $v in X$, choose a recovery sequence $overline(v)_n -> v$ with $limsup_(n -> infinity) F_n(overline(v)_n)<=F(v)$. Combining this with the almost-minimizer property yields
  $
    F(u^*) <= liminf_(k -> infinity) F_(n_k) (u_(n_k)) <= limsup_(k -> infinity) (inf_X F_(n_k) + epsilon_(n_k)) <= limsup_(n -> infinity) F_n (overline(v)_n) <= F(v).
  $
  Since $v in X$ is arbitrary, $u^*$ minimizes $F$. Taking $v = u^*$ shows $lim_(k -> infinity) F_(n_k) (u_(n_k)) = F(u^*) = min_X F$. Applying the same argument to any subsequence of $(inf_X F_n)$ (since every subsequence has a further convergent subsequence of $(u_n)$) proves $inf_X F_n -> min_X F$, and uniqueness of $u^*$ implies $u_n -> u^*$.
] <p8-cv-proof-gamma-fundamental>

#proposition("Stability under continuous perturbations and automatic lower semicontinuity")[
  If $F_n attach(arrow.r, t: Gamma) F$ on a metric space $X$, then:
  + The $Gamma$-limit $F$ is automatically lower semicontinuous on $X$;
  + For every continuous function $G : X -> RR$, $(F_n + G) attach(arrow.r, t: Gamma) (F + G)$.
] <p8-cv-prop-gamma-props>

#proof[
  For (2), if $u_n -> u$ then $G(u_n) -> G(u)$, so $liminf (F_n (u_n) + G(u_n)) = liminf F_n (u_n) + G(u) >= F(u) + G(u)$, and any recovery sequence for $F_n$ at $u$ also works for $F_n+G$.

  For (1), let $v_k->u$ and write $L=liminf_k F(v_k)$. The case $L=+infinity$ is immediate. Otherwise pass to a subsequence with $F(v_k)->L$, dropping any initial terms with $F(v_k)=+infinity$. Choose real $a_k>F(v_k)$ with $a_k->L$ (if $F(v_k)=-infinity$, one may take $a_k=-k$ at those indices). For each $k$, a recovery sequence $(w_(k,n))_n$ at $v_k$ gives a threshold $N_k$ such that for all $n>=N_k$, $d(w_(k,n),v_k)<=1/k$ and $F_n(w_(k,n))<=a_k$. Choose the $N_k$ strictly increasing. Set $u_n=w_(k,n)$ for $N_k<=n<N_(k+1)$, with arbitrary initial terms. Then $u_n->u$ and $limsup_n F_n(u_n)<=L$; the liminf inequality gives $F(u)<=L$.
] <p8-cv-proof-gamma-props>

#example([1D periodic homogenization as $Gamma$-convergence])[
  For a $1$-periodic bounded measurable conductivity $a(y)$ with $0 < alpha <= a(y) <= beta$, consider the energies $F_epsilon(u)=integral_0^1 a(x slash epsilon)|u'(x)|^2 dif x$ on $H_0^1(0,1)$, extended by $+infinity$ to $L^2(0,1)$ outside that domain. Their $Gamma$-limit in $L^2(0,1)$ is $F_0(u)=a_"hom" integral_0^1 |u'(x)|^2 dif x$ on $H_0^1(0,1)$, likewise extended by $+infinity$, where $a_"hom"=(integral_0^1 a(y)^(-1) dif y)^(-1)$ is the *harmonic mean* (#note-ref(<p15-note-gspt-homog>, [Part XV Extended Note 2])). If $a$ is not constant a.e., this is strictly less than the arithmetic mean: recovery sequences place more of the gradient where $a$ is small. For constant $a$ the two means agree.
] <p8-cv-ex-homog-gamma>

== Exercises <p8-cv-sec-exercises>

#exercise("Failure of attainment despite coercivity")[
  Consider the Bolza functional $F(u)=integral_0^1 ((u'(x)^2-1)^2+u(x)^2) dif x$ on $H_0^1(0,1)$, with value $+infinity$ when the integral diverges. Show that its finite domain is $W_0^(1,4)(0,1)$, on which it is coercive. Use sawtooth functions with $|u_n'|=1$ a.e. and $||u_n||_infinity->0$ to show that $inf F=0$, yet $F(u)>0$ for every $u$. Identify the hypothesis of @p8-cv-cor-tonelli that fails.
] <p8-cv-ex-bolza>

#exercise([A translation-invariant $C^1$ functional without $(op("PS"))_c$])[
  Let $F(u)=integral_(RR) (1 slash 2 |u'|^2+1 slash 2 u^2-1 slash 4 u^4) dif x$ on $H^1(RR)$. Show that $F$ is invariant under translations and is not coercive by considering $F(t u)$ for fixed $u!=0$. Verify that $Q(x)=sqrt(2) sech(x)$ solves $-Q''+Q-Q^3=0$. Use translates of $Q$ escaping to infinity to construct a Palais--Smale sequence at level $c=F(Q)$ with no strongly convergent subsequence.
] <p8-cv-ex-ps-failure>

#exercise([Ekeland's variational principle vs. $(op("PS"))$])[
  Recall that Ekeland's variational principle produces for any lower-bounded $C^1$ functional $F$ on a Banach space a sequence with $F(u_n) -> inf F$ and $||F'(u_n)||_(X^*) -> 0$. Show that if $F$ is bounded below and satisfies $(op("PS"))_m$ at $m = inf F$, then $F$ attains its global minimum even without reflexivity or convexity.
] <p8-cv-ex-ekeland>

#exercise([Constant sequence $Gamma$-limit equals lower semicontinuous envelope])[
  Prove that if $F_n = F$ for all $n$, then $F_n attach(arrow.r, t: Gamma) overline(F)$, where $overline(F)(u) := sup {G(u) : G <= F, G "l.s.c."}$ is the lower semicontinuous envelope of $F$.
] <p8-cv-ex-lsc-envelope>

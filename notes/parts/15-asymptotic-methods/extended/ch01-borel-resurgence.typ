#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Borel Summability, Stokes Phenomena, and Resurgence <p15-note-borel-resurgence>

Many perturbation and WKB expansions in Core Chapters 1--6 (ending in @am15-u6-chapter) are Gevrey-1: their coefficients are bounded by a factorial times a geometric factor, but the bound alone does not imply divergence. If $|a_n| tilde C n! |S|^(-n)$ for $S != 0$, Stirling's formula places the minimum among late terms near $n = |S slash z|$, with size $tilde C sqrt(2 pi |S slash z|) e^(-|S slash z|)$. A least-term estimate is not by itself a remainder theorem. For Borel-summable or resurgent series, analytic continuation of the Borel germ can also identify Stokes jumps of order $e^(-S slash z)$; a Gevrey bound alone gives no such information.

== Gevrey-1 Series and the Borel--Laplace Transform <p15-br-sec-borel>

#definition("Gevrey-1 formal power series")[
  A formal power series $hat(f)(z) = sum_(n=0)^infinity a_n z^n in CC[[z]]$ is *Gevrey-1* if there exist constants $C, A > 0$ such that
  $
    |a_n| <= C A^n n! quad (forall n in NN).
  $
  The set $CC[[z]]_1$ of Gevrey-1 formal power series is a differential subalgebra of $CC[[z]]$.
] <p15-br-def-gevrey>

#definition("Formal Borel transform and directional Laplace transform")[
  + For a formal series $hat(f)(z) = sum_(n=0)^infinity a_n z^n$, its *(minor) formal Borel transform* is the power series in the Borel variable $zeta$ defined by
    $
      (cal(B) hat(f))(zeta) := sum_(n=0)^infinity a_(n+1) / n! zeta^n.
    $
    Whenever $hat(f)$ is Gevrey-1 with $|a_n| <= C A^n n!$, the series $(cal(B) hat(f))(zeta)$ converges absolutely on the open disk $|zeta| < A^(-1)$, defining a holomorphic germ at $zeta = 0$.
  + Given a ray $arg(zeta) = theta$ and a function $phi(zeta)$ holomorphic near the ray with exponential bound $|phi(zeta)| <= K e^(c |zeta|)$ there, for some $K, c > 0$, its *directional Laplace transform* is
    $
      (cal(L)_theta phi)(z) := integral_0^(e^(i theta) infinity) e^(-zeta slash z) phi(zeta) dif zeta,
    $
    converging absolutely whenever $op("Re")(e^(i theta) slash z) > c$ (the open disk with center $e^(i theta) slash (2 c)$ and radius $1 slash (2 c)$).
] <p15-br-def-borel-laplace>

The key algebraic miracle is that $cal(B)$ converts the *differential operator* $z^2 dif slash dif z$ into simple *multiplication by $zeta$*, and converts *ordinary multiplication* of formal series into *Borel convolution*:

#theorem("Borel\u{2013}Laplace operational rules and termwise summability")[
  + *(Termwise inversion)* For every $n in NN$ and $op("Re")(z) > 0$,
    $
      integral_0^infinity e^(-zeta slash z) zeta^n / n! dif zeta = z^(n+1),
    $
    so $cal(L)_0 compose cal(B)$ acts as the identity on every monomial $z^(n+1)$ ($n >= 0$).
  + *(Algebra homomorphism via convolution)* For formal series $hat(f)(z) = sum_(n >= 1) a_n z^n$ and $hat(g)(z) = sum_(n >= 1) b_n z^n$ without constant terms, $cal(B)(hat(f) hat(g)) = (cal(B) hat(f)) * (cal(B) hat(g))$, where Borel convolution is $(phi * psi)(zeta) = integral_0^zeta phi(w) psi(zeta - w) dif w$.
  + *(Differential equation rule)* For $hat(f)(z) = sum_(n >= 1) a_n z^n$, $cal(B)(z^2 hat(f)')(zeta) = zeta dot (cal(B) hat(f))(zeta)$.
  + *(Borel summability and Watson's lemma)* If $hat(f) in CC[[z]]_1$ and $phi = cal(B) hat(f)$ continues analytically to a neighborhood of the ray $e^(i theta) RR_(>= 0)$ with $|phi(zeta)| <= K e^(c |zeta|)$ there for some $K, c > 0$, then $f_theta (z) := a_0 + (cal(L)_theta phi)(z)$ is holomorphic on $op("Re")(e^(i theta) slash z) > c$. On each closed angular subsector strictly inside $|arg(z) - theta| < pi slash 2$, there are $C, B, r > 0$ such that for all $N >= 0$ and $0 < |z| < r$ in the subsector,
    $
      abs(f_theta (z) - sum_(n=0)^N a_n z^n) <= C B^(N+1) (N+1)! |z|^(N+1).
    $
    Thus $hat(f)$ is the Gevrey-1 asymptotic expansion of $f_theta$ there. Its coefficients are unique for this function, but a function on such a sector need not be determined by its expansion.
] <p15-br-thm-borel-summability>

#proof[
  For (1), first take $z > 0$ real: substituting $u = zeta slash z$ gives $z^(n+1) integral_0^infinity e^(-u) u^n dif u = n! z^(n+1)$ by integration by parts. Both sides are holomorphic for $op("Re")(z) > 0$ (the integrand is uniformly dominated on compact subsets), so the identity extends there. Parametrizing the ray by $zeta = e^(i theta) t$ gives the same identity on a rotated ray when $op("Re")(e^(i theta) slash z) > 0$.

  For (2), compute the convolution of monomials using the Beta integral $integral_0^zeta w^j (zeta - w)^k dif w = zeta^(j + k + 1) j! k! slash (j + k + 1)!$: hence
  $
    ((w^j / j!) * (w^k / k!))(zeta) = zeta^(j + k + 1) / (j + k + 1)! = cal(B)(z^(j + 1) z^(k + 1))(zeta),
  $
  and bilinearity extends this term-by-term to all formal power series without constant terms.

  For (3), $z^2 (z^(n+1))' = (n + 1) z^(n+2)$, whose Borel transform is $(n + 1) zeta^(n+1) slash (n + 1)! = zeta dot (zeta^n slash n!) = zeta dot cal(B)(z^(n+1))(zeta)$.

  For (4), write $phi(zeta) = sum_(n=0)^(N-1) b_n zeta^n + R_N (zeta)$, where $b_n = a_(n+1) slash n!$. Choose $rho > 0$ so that Cauchy's estimate gives $|b_n| <= M (2 rho)^(-n)$. For $t <= rho$, summing the Taylor tail at $zeta = e^(i theta) t$ bounds it by $2 M (t slash rho)^N$. For $t >= rho$, each Taylor monomial is bounded by $M 2^(-n) (t slash rho)^N$ for $n < N$, and the exponential bound on $phi$ still holds. Hence for all $N$ and $t >= 0$,
  $
    |R_N (e^(i theta) t)| <= (2 M + K) (t slash rho)^N e^(c t).
  $
  On any stated subsector and for $|z|$ small enough, $op("Re")(e^(i theta) slash z) - c >= d slash |z|$ for some $d > 0$. The integrated remainder is bounded by $(2 M + K) rho^(-N) N! (|z| slash d)^(N+1)$, by the Gamma integral. Termwise inversion of the Taylor polynomial gives the stated estimate. The same exponential decay on compact subsets of the convergence disk justifies holomorphy.
] <p15-br-proof-borel-summability>

== Exact Calculation of a Stokes Jump: Euler's Divergent Series <p15-br-sec-euler>

#example("Euler's series, its Borel pole, and the non-perturbative Stokes jump")[
  Consider the linear ODE $z^2 y' + y = z$. Substituting a formal power series $hat(E)(z) = sum_(n=0)^infinity a_(n+1) z^(n+1)$ forces $a_1 = 1$ and $a_(n+1) = -n a_n$, yielding *Euler's divergent series*
  $
    hat(E)(z) = sum_(n=0)^infinity (-1)^n n! z^(n+1),
  $
  whose radius of convergence is $0$! Applying the Borel transform (@p15-br-thm-borel-summability (3)) turns the ODE $z^2 y' + y = z$ into the *algebraic* equation $(zeta + 1) (cal(B) hat(E))(zeta) = 1$, giving immediately
  $
    (cal(B) hat(E))(zeta) = sum_(n=0)^infinity (-1)^n zeta^n = 1 / (1 + zeta) quad (|zeta| < 1).
  $
  The continuation $1 slash (1 + zeta)$ has a single simple pole at $zeta = -1$ (on the ray $theta = pi$).
  - In directions $theta != pi$ modulo $2 pi$, $E_theta (z) = integral_0^(e^(i theta) infinity) (e^(-zeta slash z) slash (1 + zeta)) dif zeta$ is holomorphic for $op("Re")(e^(i theta) slash z) > 0$ and has expansion $hat(E)(z)$ in closed proper subsectors. Applying $z^2 dif slash dif z + 1$ under the integral cancels the denominator and gives $z$ by termwise inversion for $n = 0$.
  - The two lateral sums $E_(pi^-)$ and $E_(pi^+)$ come from rays just below and just above $pi$ in _angle_. For $z$ near the negative direction, the contour runs outward along $pi - delta$, counterclockwise along the closing arc, and inward along $pi + delta$, positively enclosing $-1$. The exponential makes the arc at infinity vanish. By the residue theorem (#part-ref(<cha-c02>, [Part VII Chapter 2])),
    $
      E_(pi^-)(z) - E_(pi^+)(z) = 2 pi i op("Res")_(zeta = -1) (e^(-zeta slash z) / (1 + zeta)) = 2 pi i e^(1 slash z).
    $
  The jump is a multiple of the exact homogeneous solution $e^(1 slash z)$, invisible to every algebraic order as $z -> 0^-$; the pole position $S = -1$ and residue of the continued Borel transform determine its exponent and multiplier.
] <p15-br-ex-euler-series>

#remark("Resurgence, transseries, and exact WKB")[
  Jean #("\u{00C9}")calle's *resurgence theory* generalizes @p15-br-ex-euler-series. In suitable nonlinear ODEs, difference equations, and exact WKB problems, one works with a *transseries* combining power series and exponential sectors $e^(-S_k slash z)$. When resurgence relations hold, the local data at a continued Borel singularity $zeta = S_k$ are related to the series in the corresponding exponential sector. In exact WKB, relevant Borel singularities are associated with action integrals such as $S(x) = integral_(x_0)^x sqrt(q(t)) dif t$; the Stokes directions are determined by their arguments relative to the chosen Laplace ray.
] <p15-br-rem-resurgence>

#reference-note[
  See O. Costin, *Asymptotics and Borel Summability* (2009), Chs. 1 & 4; C. Mitschi and D. Sauzin, *Divergent Series, Summability and Resurgence I* (Springer LNM 2153, 2016); and A. Voros, "The return of the quartic oscillator," *Ann. Inst. H. Poincar#("\u{00E9}")* 39 (1983). The Lean 4 companion module `AsymptoticMethods.BorelResurgence` formalizes Gevrey-1 series, the formal Borel transform, termwise Borel--Laplace inversion for real $z > 0$ ($Gamma(n+1) = n!$), the Beta integral for real $zeta$, the formal Borel convolution and differential identities, and Euler's series Borel transform (#ref(<p15-br-def-gevrey>)--@p15-br-ex-euler-series).
]

== Exercises <p15-br-sec-exercises>

#exercise("Optimal truncation of Euler's series")[
  For $z > 0$ small, find the index $N(z)$ minimizing the term size $n! z^(n+1)$ in Euler's series $hat(E)(z)$, and use Stirling's formula to show that the minimal term has size $tilde sqrt(2 pi z) e^(-1 slash z)$. Compare its exponential scale with the size of the Stokes jump at $-z$ in @p15-br-ex-euler-series.
] <p15-br-exer-optimal>

#exercise("Beta integral and Borel convolution")[
  Verify directly by integration by parts that $integral_0^zeta w^j (zeta - w)^k dif w = zeta^(j + k + 1) j! k! slash (j + k + 1)!$ for all $j, k in NN$, completing the algebraic proof of @p15-br-thm-borel-summability (2).
] <p15-br-exer-beta>

#exercise("Borel transform of a shifted pole")[
  Find the unique formal power series solution $hat(y)(z) = sum_(n >= 1) a_n z^n$ of $z^2 y' - S y = -z$ ($S != 0$), compute its Borel transform $(cal(B) hat(y))(zeta)$, locate its Borel singularity, and compute the exact Stokes jump across the ray through $S$, taking the lower-angle sum minus the upper-angle sum.
] <p15-br-exer-shifted>

#import "/notes/common/template.typ": definition, theorem, lemma, proposition, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note, lean-source
#import "/notes/common/template.typ": pdf-math-align, pdf-math-break
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/09-differential-geometry/lib.typ": reading-guide
#import "/notes/common/diagrams.typ": dgm-img
#import "/notes/common/lean.typ": lean-snippet

= Differential forms, exterior derivative and Stokes <dg-ch02>

In Chapter 1, tangent vectors pushed forward along any smooth map $f : M -> N$, yet vector fields did not: for a vector field $X$ on $M$, the vectors $dif f_p (X_p)$ need not agree for points $p$ in the same fiber, and even if they do, the resulting values on $f(M)$ need not extend uniquely or smoothly to $N$. Covectors and covariant tensors avoid that obstruction because they pull back contravariantly along *every* smooth map.

At the same time, multivariable calculus leaves two coordinate puzzles unanswered on curved manifolds: why do ordinary partial derivatives of tensor components fail to form a tensor, and why do integrals of differential forms transform with signed determinants rather than absolute values? Alternating differential forms answer both questions together, uniting gradient, curl, divergence, and the fundamental theorem of calculus into the exterior derivative $dif$ and Stokes' theorem.

#prerequisites[
  - *Formal Part IX Chapter 1:* Smooth manifolds with and without boundary (@dg-def-atlas, @dg-def-manifold-boundary, @dg-prop-boundary-smooth), smooth partitions of unity (@dg-ch01-thm-partition-unity), tangent/cotangent bundles and differentials (@dg-def-tangent), and tensor fields (@dg-def-tensor-field).
  - *Formal linear algebra and calculus (Parts IV & VI):* Dual spaces, alternating multilinear maps, and determinants from Part IV (#part-ref(<co3-unit-modules>, [Modules and Vector Spaces]), #part-ref(<co3-unit-operators>, [Linear Operators and Structure])); multivariable partial derivatives, symmetry of mixed partials, the fundamental theorem of calculus, and the Euclidean change-of-variables formula from Part VI (#part-ref(<ra-u03-sec-multivariable>, [Chapter 3 (multivariable differentiation)]), #part-ref(<ra-u04>, [integration])).
  - *Informal intuition (for motivation only):* Classical line integrals, surface flux, curl, and divergence in $RR^3$ illustrate exterior algebra and Stokes' theorem without entering Core proofs.
]

#reading-guide((
  (
    [Exterior algebra, differential forms, and pullback],
    [Lee, *Introduction to Smooth Manifolds*, 2nd ed., Ch. 14, pp. 349--364; Bott--Tu, Ch. 1],
    [@dg-ch02-sec-forms],
  ),
  (
    [Exterior derivative and exterior-calculus identities],
    [Lee, Ch. 14, pp. 365--376; MIT OCW 18.965, L31],
    [@dg-ch02-sec-exterior-derivative],
  ),
  (
    [The Poincar#("\u{00E9}") lemma on star-shaped domains],
    [Lee, Ch. 17, pp. 444--450; Bott--Tu, Ch. 1, #("\u{00A7}")4; MIT OCW 18.965, L32],
    [@dg-ch02-sec-poincare],
  ),
  (
    [Orientation, integration, and Stokes' theorem],
    [Lee, Chs. 15--16, pp. 377--439],
    [@dg-ch02-sec-stokes],
  ),
))

== Exterior algebra and pullback <dg-ch02-sec-forms>

On an $n$-dimensional real vector space $V$, a covariant $k$-tensor is *alternating* if swapping any two input vectors negates its output (equivalently, it vanishes whenever two arguments coincide). Writing $Lambda^k V^*$ for the space of alternating $k$-linear maps $V^k -> RR$, the *wedge product* of $alpha in Lambda^p V^*$ and $beta in Lambda^q V^*$ is the alternating $(p + q)$-form defined on basis covectors by the determinant-normalized skew-symmetrization
$
  (alpha and beta)(v_1, ..., v_(p+q)) = 1 / (p! q!) sum_(sigma in S_(p+q)) op("sgn")(sigma) alpha(v_(sigma(1)), ..., v_(sigma(p))) beta(v_(sigma(p+1)), ..., v_(sigma(p+q))).
$
With this convention, $(dif x^1 and ... and dif x^n)(e_1, ..., e_n) = 1$, matching the determinant of a $n times n$ matrix of vectors without an extraneous $n!$ factor.

#definition("Differential forms")[
  A smooth *differential $k$-form* on a smooth $n$-manifold $M$ is a smooth
  section of $Lambda^k T^* M$; its value $omega_p$ is an alternating $k$-linear map $(T_p M)^k -> RR$ (with $0$-forms defined as smooth functions $C^oo (M)$):
  $
    forall p in M, forall v_1, ..., v_k in T_p M, forall sigma in S_k, \
    omega_p (v_(sigma(1)), ..., v_(sigma(k))) = op("sgn")(sigma) omega_p (v_1, ..., v_k).
  $
  For $k > n$, the pigeonhole principle forces any alternating $k$-linear map on an $n$-dimensional space to repeat a basis direction, so the only $k$-form is zero. Write $Omega^k (M)$ for
  the real vector space of smooth $k$-forms and $Omega^bullet (M) = plus.o.big_(k=0)^n Omega^k (M)$ for the graded
  algebra under the wedge product $and$.
] <dg-def-form>

In local coordinates $x^1, ..., x^n$, the basis $k$-forms $dif x^(i_1) and ... and dif x^(i_k)$ with strictly increasing multi-indices $I = (i_1 < ... < i_k)$ span $Lambda^k T_p^* M$ (dimension $binom(n, k)$), giving every $k$-form a unique representation
$
  omega = sum_(i_1 < ... < i_k) omega_(i_1 ... i_k) dif x^(i_1) and ... and dif x^(i_k),
$
or equivalently, with skew-symmetric coefficients $omega_(i_1 ... i_k)$ summed over all $k$-tuples,
$
  omega = 1 / (k!) sum_(i_1, ..., i_k) omega_(i_1 ... i_k) dif x^(i_1) and ... and dif x^(i_k).
$
The wedge product is associative and graded-commutative:
$
  alpha and beta = (-1)^(p q) beta and alpha quad (alpha in Omega^p (M), beta in Omega^q (M)).
$
In particular, if $alpha$ has odd degree $p$, then $alpha and alpha = -alpha and alpha$ forces $alpha and alpha = 0$; symmetric covariant tensors such as $dif x times.o dif x$ cannot track signed area or orientation because swapping inputs does not negate them.

#example("Wedge products in R^3 and signed area")[
  On $RR^3$, take the $1$-forms $alpha = a_1 dif x + a_2 dif y + a_3 dif z$ and $beta = b_1 dif x + b_2 dif y + b_3 dif z$. Using $dif x and dif x = 0$ and $dif y and dif x = -dif x and dif y$ gives
  $
    alpha and beta &= (a_2 b_3 - a_3 b_2) dif y and dif z + (a_3 b_1 - a_1 b_3) dif z and dif x \
                   &quad + (a_1 b_2 - a_2 b_1) dif x and dif y,
  $
  recovering the cross product $a times b$. Wedging further with $gamma = c_1 dif x + c_2 dif y + c_3 dif z$ yields
  $
    alpha and beta and gamma = det mat(a_1, a_2, a_3; b_1, b_2, b_3; c_1, c_2, c_3) dif x and dif y and dif z,
  $
  measuring the signed volume of the parallelepiped spanned by $a, b, c$.
] <dg-ex-wedge-r3>

Because differentials map tangent vectors forward, dualizing sends forms backward along *any* smooth map $f : M -> N$ without rank or invertibility hypotheses.

#definition("Pullback of a form")[
  For a smooth map $f : M -> N$, the *pullback* $f^* : Omega^k (N) -> Omega^k (M)$ is defined on $0$-forms by $f^* h = h compose f$, and on $k$-forms ($k >= 1$) by
  $
    (f^* omega)_p (v_1, ..., v_k) = omega_(f(p)) (dif f_p (v_1), ..., dif f_p (v_k)) quad (v_i in T_p M).
  $
] <dg-def-pullback>

#proposition("Functoriality and wedge compatibility of pullback")[
  For smooth maps $f : M -> N$ and $g : N -> P$ and forms $alpha, beta in Omega^bullet (N)$, pullback is a graded algebra homomorphism:
  $ f^* (alpha and beta) = f^* alpha and f^* beta, quad (g compose f)^* = f^* compose g^*, quad "and" quad "id"_M^* = "id". $
] <dg-prop-pullback-props>

#proof[
  Each identity holds pointwise on tangent vectors. For composition, the chain rule $dif(g compose f)_p = dif g_(f(p)) compose dif f_p$ gives
  $
    ((g compose f)^* omega)_p (v_1, ..., v_k) &= omega_(g(f(p))) (dif g_(f(p)) (dif f_p v_1), ..., dif g_(f(p)) (dif f_p v_k)) \
      &= (f^* (g^* omega))_p (v_1, ..., v_k).
  $
  Multilinearity and alternation are preserved because every slot is composed with the same linear map $dif f_p$. Finally, substituting $dif f_p v_j$ into the alternating-sum formula for $alpha and beta$ directly yields $(f^* alpha and f^* beta)_p (v_1, ..., v_(p+q))$.
]

In coordinates $y^j = f^j (x)$, pullback simply substitutes $y^j |-> f^j (x)$ and $dif y^j |-> sum_i (partial f^j / partial x^i) dif x^i$ and expands using bilinearity and wedge antisymmetry.

#dgm-img("differential-geometry-chapters-ch02-forms-integration-41")

#example("Pulling back polar angle")[
  On $RR^2 without {0}$, consider the smooth $1$-form
  $
    dif theta = (-y dif x + x dif y) / (x^2 + y^2).
  $
  Let $R > 0$ and parametrize the circle by $c : [0, 2 pi] -> RR^2 without {0}$, $c(t) = (R cos t, R sin t)$. Substituting $x = R cos t$, $y = R sin t$, $dif x = -R sin t dif t$, and $dif y = R cos t dif t$ gives
  $
    c^* dif theta = ((-R sin t)(-R sin t dif t) + (R cos t)(R cos t dif t)) / R^2 = (sin^2 t + cos^2 t) dif t = dif t.
  $
  Its period around the circle is therefore $integral_c dif theta = integral_0^(2 pi) dif t = 2 pi$. The form is globally smooth even though no continuous single-valued angle function exists globally on $RR^2 without {0}$; its nonzero period detects the puncture.
] <dg-ex-polar-form>

== Exterior derivative <dg-ch02-sec-exterior-derivative>

In Chapter 1, we saw that naive coordinate partial derivatives $(partial_i partial_j f)$ do not define a tensor because the chain rule introduces second derivatives of coordinate transitions. Remarkably, if we differentiate only *alternating* forms and antisymmetrize the new index via the wedge product, every second derivative of a transition map cancels by symmetry of mixed partials.

#definition("Exterior derivative in coordinates")[
  In a coordinate chart $(U, x^1, ..., x^n)$, write a smooth $k$-form uniquely as $omega = sum_(i_1 < ... < i_k) omega_I dif x^I$, and set
  $
    dif omega = sum_I sum_(j=1)^n (partial_j omega_I) dif x^j and dif x^I = sum_I dif omega_I and dif x^I.
  $
  On $0$-forms, $dif f = sum_j (partial_j f) dif x^j$ agrees with the differential of Chapter 1.
] <dg-def-exterior-derivative>

Let us verify right away why this coordinate formula defines a global operator $dif : Omega^k (M) -> Omega^(k+1)(M)$ independent of the chosen chart. Suppose $(V, tilde(x))$ is an overlapping chart. On $U inter V$,
$
  dif tilde(x)^i = sum_a (partial tilde(x)^i) / (partial x^a) dif x^a.
$
Applying the $x$-coordinate operator $dif_x$ gives
$
  dif_x (dif tilde(x)^i) = sum_(a, b) (partial^2 tilde(x)^i) / (partial x^b partial x^a) dif x^b and dif x^a = 0
$
because $(partial^2 tilde(x)^i) / (partial x^b partial x^a)$ is symmetric in $(a, b)$ while $dif x^b and dif x^a$ is skew-symmetric. Together with the graded Leibniz rule proved below,
$
  dif_x (omega_I dif tilde(x)^I) = dif_x (omega_I) and dif tilde(x)^I = dif_(tilde(x)) (omega_I dif tilde(x)^I),
$
so both charts produce the identical $(k+1)$-form.

#theorem("The exterior-calculus identities")[
  For smooth forms $alpha in Omega^p (M)$, $beta in Omega^q (M)$, $omega in Omega^k (N)$, and a smooth map $f : M -> N$,
  + *(Graded Leibniz rule)* $dif(alpha and beta) = dif alpha and beta + (-1)^p alpha and dif beta$;
  + *(Nilpotency)* $dif(dif alpha) = 0$; and
  + *(Naturality)* $dif(f^* omega) = f^* (dif omega)$.
] <dg-thm-exterior-calculus>

*Proof strategy.* Reduce all three identities to local coordinate monomials $h dif x^(i_1) and ... and dif x^(i_k)$. Moving a coordinate differential $dif x^j$ past a $p$-form generates the sign $(-1)^p$, Clairaut--Schwarz symmetry cancels $dif^2$, and the chain rule reduces naturality on monomials to $0$-forms.

#proof[
  *(i) Graded Leibniz.* By linearity, test on monomials $alpha = a dif x^I$ ($|I| = p$) and $beta = b dif x^J$ ($|J| = q$). Then
  $
    dif(a b dif x^I and dif x^J) &= sum_j ((partial_j a) b + a (partial_j b)) dif x^j and dif x^I and dif x^J \
      &= (dif a and dif x^I) and (b dif x^J) + (-1)^p (a dif x^I) and (dif b and dif x^J),
  $
  because commuting the $1$-form $dif x^j$ past the $p$-form $dif x^I$ contributes $(-1)^p$.

  *(ii) Nilpotency.* On $alpha = a dif x^I$, differentiating twice in coordinates gives
  $
    dif(dif alpha) = sum_(i, j) (partial_i partial_j a) dif x^i and dif x^j and dif x^I = 0,
  $
  because diagonal terms have $dif x^i and dif x^i = 0$ and off-diagonal pairs $(i, j)$ and $(j, i)$ cancel by symmetry of mixed partial derivatives ($partial_i partial_j a = partial_j partial_i a$ for $C^2$ coefficients) and $dif x^i and dif x^j = -dif x^j and dif x^i$.

  *(iii) Naturality.* On a $0$-form $h in C^oo (N)$, the chain rule reads $dif(h compose f) = f^* (dif h)$. In particular, for any target coordinate function $y^i$, $dif(f^* dif y^i) = dif(dif (y^i compose f)) = 0$ by (ii). Writing locally $alpha = h dif y^(i_1) and ... and dif y^(i_k)$, repeated application of (i) and $f^* (u and v) = f^* u and f^* v$ (@dg-prop-pullback-props) gives
  $
    dif(f^* alpha) &= dif(f^* h) and f^* dif y^(i_1) and ... and f^* dif y^(i_k) \
      &= f^* (dif h and dif y^(i_1) and ... and dif y^(i_k)) = f^* (dif alpha).
  $
  Note that $dif^2 = 0$ uses $C^2$ regularity of the form coefficients; smooth forms satisfy it automatically.
]

#example("Gradient, curl, and divergence in R^3")[
  On $RR^3$, $dif$ reproduces the three vector-calculus derivatives:
  - On a $0$-form $f$, $dif f = (partial_x f) dif x + (partial_y f) dif y + (partial_z f) dif z$ encodes $nabla f$.
  - On a $1$-form $alpha = P dif x + Q dif y + R dif z$,
    $
      dif alpha &= (partial_y R - partial_z Q) dif y and dif z + (partial_z P - partial_x R) dif z and dif x \
                &quad + (partial_x Q - partial_y P) dif x and dif y,
    $
    encoding the curl $nabla times (P, Q, R)$.
  - On a $2$-form $beta = A dif y and dif z + B dif z and dif x + C dif x and dif y$,
    $
      dif beta = (partial_x A + partial_y B + partial_z C) dif x and dif y and dif z,
    $
    encoding the divergence $nabla dot (A, B, C)$.
  Thus $dif^2 = 0$ unifies the identities $nabla times (nabla f) = 0$ and $nabla dot (nabla times F) = 0$.
] <dg-ex-grad-curl-div>

The coordinate formula used by Mathlib defines the same alternating derivative
on normed vector spaces, with explicit $C^2$ regularity. Its current bundled API
is *not* a theory of forms on arbitrary manifolds; the verified Lean result
below is intentionally stated only in that model setting.

#lean-source("lean/DifferentialGeometry/DifferentialForms.lean", "dg-extderiv")
#lean-snippet("/lean/DifferentialGeometry/DifferentialForms.lean", "dg-extderiv")

== Poincar#("\u{00E9}") lemma <dg-ch02-sec-poincare>

Because $dif^2 = 0$, every *exact* form $omega = dif eta$ is automatically *closed* ($dif omega = 0$). Does every closed form admit a primitive $eta$? On $RR^2 without {0}$, @dg-ex-polar-form already showed the answer is globally *no*: $dif theta$ is closed, yet if $dif theta = dif f$ globally then its integral around the unit circle would be $f(c(2 pi)) - f(c(0)) = 0$ instead of $2 pi$. *Locally*, however---on any domain star-shaped about a point---closed positive-degree forms are always exact.

#theorem("Poincar\u{00E9} lemma on a star-shaped domain")[
  Let $U subset.eq RR^n$ be open, contain $0$, and be star-shaped about $0$. If $omega in Omega^k (U)$ is closed ($dif omega = 0$) and $k > 0$, then $omega = dif eta$ for some $(k - 1)$-form $eta in Omega^(k-1)(U)$; for $k = 0$, closed functions ($dif f = 0$) are constant on $U$:
  $
    U "star-shaped about" 0 &<=> 0 in U "and" forall x in U, forall t in [0, 1], t x in U; \
    k > 0 and dif omega = 0 &==> exists eta in Omega^(k-1)(U), quad omega = dif eta, \
    k = 0 and dif f = 0 &==> exists c in RR, forall x in U, quad f(x) = c.
  $
] <dg-thm-poincare>

*Proof strategy.* Radial contraction $t |-> t x$ shrinks $U$ to the origin. Contracting $omega_(t x)$ with the radial vector $x$ and integrating $t^(k-1)$ from $0$ to $1$ defines a linear homotopy operator $K : Omega^k (U) -> Omega^(k-1)(U)$ satisfying $dif K omega + K dif omega = omega$, which solves $dif(K omega) = omega$ whenever $dif omega = 0$.

#proof[
  For $k = 0$, $dif f = 0$ means all partial derivatives vanish; on a segment $t |-> t x$ inside star-shaped $U$, $(dif / (dif t)) f(t x) = 0$ gives $f(x) = f(0)$.

  Assume $k >= 1$. By linearity it suffices to prove the homotopy identity $dif(K omega) + K(dif omega) = omega$ on a monomial $omega = f(x) dif x^(i_1) and ... and dif x^(i_k)$ (with $I = (i_1, ..., i_k)$). Define the radial homotopy operator $K : Omega^k (U) -> Omega^(k-1)(U)$ by contracting with $x$ along the radial ray:
  $
    (K omega)_x (v_1, ..., v_(k-1)) = integral_0^1 t^(k-1) omega_(t x)(x, v_1, ..., v_(k-1)) dif t.
  $
  Explicitly, writing $dif x^I$ with $x$ inserted into slot $r$ gives
  $
    K omega = sum_(r=1)^k (-1)^(r-1) (integral_0^1 t^(k-1) f(t x) dif t) x^(i_r) dif x^(i_1) and ... and hat(dif x^(i_r)) and ... and dif x^(i_k).
  $
  Differentiating under the integral sign with respect to $x^j$ (valid because $f$ is smooth and $[0, 1]$ is compact) hits either the factor $x^(i_r)$ (giving $delta^j_(i_r)$ and summing over $r = 1, ..., k$ to $k dif x^I$) or $f(t x)$ (contributing an extra factor $t (partial_j f)(t x)$):
  $
    dif(K omega) &= k (integral_0^1 t^(k-1) f(t x) dif t) dif x^I \
      &quad + sum_(j=1)^n sum_(r=1)^k (-1)^(r-1) (integral_0^1 t^k (partial_j f)(t x) dif t) x^(i_r) #pdf-math-break
      #pdf-math-align #context if target() == "paged" { $quad quad$.body }
      dif x^j and dif x^(i_1) and ... and hat(dif x^(i_r)) and ... and dif x^(i_k).
  $
  On the other hand, $dif omega = sum_(j=1)^n (partial_j f)(x) dif x^j and dif x^I$ is a $(k + 1)$-form, so contracting $x$ into $dif omega$ in $K(dif omega)$ hits either the leading $dif x^j$ (contributing $x^j (partial_j f)(t x) dif x^I$) or the $r$-th position of $dif x^I$ (giving $-(-1)^(r-1) x^(i_r) dif x^j and ... and hat(dif x^(i_r)) and ...$, which cancels the second double sum in $dif(K omega)$ term by term!). Adding the two expressions therefore leaves only
  $
    dif(K omega) + K(dif omega) &= (integral_0^1 (k t^(k-1) f(t x) + t^k sum_(j=1)^n x^j (partial_j f)(t x)) dif t) dif x^I \
      &= (integral_0^1 (dif / (dif t)) [t^k f(t x)] dif t) dif x^I = [t^k f(t x)]_0^1 dif x^I = f(x) dif x^I = omega,
  $
  since $k >= 1$ makes $0^k f(0) = 0$. When $dif omega = 0$, setting $eta = K omega$ gives $dif eta = omega$.
]

#example("Explicit radial primitives on R^2 and R^3")[
  On $RR^2$, let $omega = dif x and dif y$ ($k = 2$). Its radial primitive is
  $
    K(dif x and dif y) = (integral_0^1 t dif t) (x dif y - y dif x) = 1 / 2 (x dif y - y dif x),
  $
  and indeed $dif (1/2 (x dif y - y dif x)) = dif x and dif y$. On $RR^3$, the $2$-form $beta = y z dif y and dif z + x z dif z and dif x + x y dif x and dif y$ satisfies $dif beta = 0$; applying $K$ gives
  $
    K beta = 1 / 3 (y z (y dif z - z dif y) + x z (z dif x - x dif z) + x y (x dif y - y dif x)),
  $
  whose exterior derivative is $beta$.
] <dg-ex-poincare-explicit>

#remark("Local versus global exactness")[
  Every closed positive-degree form is locally exact (on every coordinate ball), yet global exactness can fail whenever the manifold has topological holes. The polar-angle form @dg-ex-polar-form is the prototype: $dif theta$ is closed on $RR^2 without {0}$, which is not star-shaped, and its nonzero loop integral obstructs any global primitive. Chapter 8 turns this gap between closed and exact forms into de Rham cohomology.
]

== Integration and Stokes' theorem <dg-ch02-sec-stokes>

To integrate a top-degree $n$-form over an $n$-manifold $M$ independently of coordinates, notice how $n$-forms transform under a diffeomorphism $Phi = psi compose phi^(-1)$ on $RR^n$:
$ Phi^* (h dif y^1 and ... and dif y^n) = (h compose Phi) det(D Phi) dif x^1 and ... and dif x^n. $
Ordinary multivariable change of variables carries $|det(D Phi)|$, not $det(D Phi)$. An orientation lets us keep track of the sign of each chart, so the signed change of variables gives a well-defined integral.

#definition("Orientation of a smooth manifold")[
  An *orientation* on a smooth $n$-manifold $M$ (with or without boundary) is a smoothly varying choice of positive ray in each one-dimensional space $Lambda^n T_p^* M$. Locally a smooth nowhere-vanishing $n$-form spans the positive ray. In dimension $0$, this amounts to a sign $plus.minus 1$ at every point, since $Lambda^0 T_p^* M = RR$.

  A nowhere-vanishing smooth $n$-form is called a *volume form*; it defines an orientation by taking its positive multiples. Conversely, on an oriented manifold, patch local positive generators by a smooth partition of unity to obtain a positive volume form. Two volume forms specify the same orientation exactly when one is a positive smooth multiple of the other.

  A chart is *positively oriented* when its coordinate volume form spans the positive ray, and *negatively oriented* when it spans the opposite ray. On a connected chart its sign is constant. Transitions between positive charts have positive Jacobian determinant; for a boundaryless manifold of dimension $n >= 1$, the positive charts form a maximal positive subatlas of the given smooth atlas.
] <dg-def-orientation>

#example("Orientable circle versus the non-orientable M\u{00F6}bius strip")[
  The circle $S^1$ is orientable: overlapping angle charts differ by translations $theta |-> theta + c$ with derivative $+1 > 0$. By contrast, the open M#("\u{00F6}")bius strip (obtained from $RR times (-1, 1)$ by imposing $(t, y) ~ (t + 1, -y)$) reverses orientation once around its core circle, so no atlas can have everywhere-positive transition Jacobians and no nowhere-vanishing $2$-form exists on it.
] <dg-ex-mobius-nonorientable>

#recall("Smooth partitions of unity")[
  By @dg-ch01-thm-partition-unity, every open cover $(U_i)$ of a Hausdorff, second-countable smooth manifold admits a locally finite family of smooth functions $rho_i : M -> [0, 1]$ with $op("supp")(rho_i) subset.eq U_i$ and $sum_i rho_i = 1$.
]

#definition("Integration of a compactly supported top form")[
  Let $M$ be an oriented smooth $n$-manifold (possibly with boundary) and let $omega in Omega^n (M)$ have compact support. For $n >= 1$, choose a locally finite cover by connected charts $(U_i, phi_i)$ and a subordinate smooth partition of unity $(rho_i)$. Let $epsilon_i in {+1, -1}$ be the orientation sign of the chart. Define
  $
    integral_M omega := sum_i epsilon_i integral_(phi_i (U_i)) (phi_i^(-1))^* (rho_i omega),
  $
  where each chart integral means ordinary Euclidean integration of the coefficient of $dif x^1 and ... and dif x^n$. For $n = 0$ use the signed sum $integral_M omega = sum_(p in M) epsilon(p) omega(p)$, with $epsilon(p)$ the sign of the point.

  When $M$ is compact, every smooth top form has compact support.
] <dg-def-top-form-integral>

#proposition("Independence of integration data")[
  The value of $integral_M omega$ is independent of the chart cover and the subordinate partition of unity.
] <dg-prop-integral-independence>

*Proof strategy.* Refine any two oriented chart covers and partitions of unity to the common product partition $rho_i sigma_j$ supported on overlaps $U_i inter V_j$, where the signs of the two charts account for the sign of the transition Jacobian determinant.

#proof[
  The signed sum in dimension $0$ is intrinsic. For $n >= 1$, let $(U_i, phi_i, rho_i)$ and $(V_j, psi_j, sigma_j)$ be two covers with subordinate partitions of unity, and write $epsilon_i$ and $epsilon_j^prime$ for the chart signs. Because $op("supp")(omega)$ is compact and the families are locally finite, only finitely many terms $rho_i sigma_j omega$ are nonzero. Since $sum_j sigma_j = 1$,
  $
    sum_i epsilon_i integral_(phi_i (U_i)) (phi_i^(-1))^* (rho_i omega) = sum_(i, j) epsilon_i integral_(phi_i (U_i inter V_j)) (phi_i^(-1))^* (rho_i sigma_j omega).
  $
  On each overlap $U_i inter V_j$, the transition map $Phi = psi_j compose phi_i^(-1)$ has $op("sgn")(det(D Phi)) = epsilon_i epsilon_j^prime$ by the transformation law for coordinate volume forms. If $(psi_j^(-1))^* (rho_i sigma_j omega) = g_(i j)(y) dif y^1 and ... and dif y^n$, then the integrand from the $i$-th chart is $(g_(i j) compose Phi) det(D Phi) dif x^1 and ... and dif x^n$. With $epsilon_i det(D Phi) = epsilon_j^prime |det(D Phi)|$, change of variables yields
  $
    epsilon_i integral_(phi_i (U_i inter V_j)) (phi_i^(-1))^* (rho_i sigma_j omega) = epsilon_j^prime integral_(psi_j (U_i inter V_j)) (psi_j^(-1))^* (rho_i sigma_j omega).
  $
  Summing over $i$ using $sum_i rho_i = 1$ gives $sum_j epsilon_j^prime integral_(psi_j (V_j)) (psi_j^(-1))^* (sigma_j omega)$.
]

#example("Orientation sign in integration")[
  On the positively (counterclockwise) oriented unit circle $S^1$, the angular $1$-form
  $alpha = (x dif y - y dif x) / (2 pi)$ pulls back under $t |-> (cos t, sin t)$ to $(dif t) / (2 pi)$, giving $integral_(S^1) alpha = 1$. Reversing the orientation reverses the sign assigned to each fixed chart and changes the integral to $-1$.
] <dg-ex-integral-orientation>

#example("Area of the unit disk")[
  With the standard orientation on $D^2 = {(x, y) in RR^2 : x^2 + y^2 <= 1}$, the
  standard area $2$-form satisfies
  $
    integral_(D^2) dif x and dif y = pi,
  $
  agreeing with the Euclidean area integral of the constant function $1$ over the disk.
] <dg-ex-area-disk>

As fixed in the notation section, the induced orientation on $partial M$ is *outward-normal first*: a basis $(v_1, ..., v_(n-1))$ of $T_p (partial M)$ is positively oriented when $(nu_"out", v_1, ..., v_(n-1))$ is positively oriented in $T_p M$. In a boundary chart modeled on $H^n = {x_n >= 0}$, we can take $nu_"out" = -partial_n$. Moving this vector from the last position to the first contributes $(-1)^(n-1)$, and the minus sign contributes another $-1$. Thus if the chart sign is $epsilon$, the coordinate boundary frame $(partial_1, ..., partial_(n-1))$ has sign $epsilon (-1)^n$ in the boundary orientation. For $n = 1$, this is the sign of the boundary point.

#theorem("Stokes' theorem")[
  Let $M$ be a compact oriented smooth $n$-manifold with boundary, with $n >= 1$, and let
  $omega in Omega^(n-1)(M)$ be smooth up to the boundary. Then
  $
    integral_M dif omega = integral_(partial M) omega.
  $
  For a noncompact oriented manifold the same identity
  holds whenever $omega$ has compact support (with the outward-normal-first boundary orientation).
] <dg-thm-stokes>

*Proof strategy.* Use a smooth partition of unity subordinate to a cover by interior and boundary charts to split $omega = sum_i rho_i omega$ into finitely many forms each supported in a single chart. In each chart, Fubini's theorem and the one-dimensional fundamental theorem of calculus vanish all tangential derivatives and reduce the normal derivative to the boundary evaluation.

#proof[
  Choose a locally finite cover of $M$ by connected interior and boundary charts and a subordinate partition of unity $(rho_i)$ from @dg-ch01-thm-partition-unity. By compactness of $op("supp")(omega)$, only finitely many $rho_i omega$ are nonzero. Thus $omega = sum_i rho_i omega$ and $dif omega = sum_i dif(rho_i omega)$ as finite sums, and it suffices to verify $integral_M dif eta = integral_(partial M) eta$ for $eta$ compactly supported inside a single chart $(U, phi)$ of orientation sign $epsilon$.

  Write the pulled-back form in coordinates as
  $
    (phi^(-1))^* eta = sum_(j=1)^n (-1)^(j-1) a_j dif x^1 and ... and hat(dif x^j) and ... and dif x^n,
  $
  where each coefficient $a_j$ is smooth and compactly supported inside $phi(U)$. Exterior differentiation yields
  $
    (phi^(-1))^* (dif eta) = (sum_(j=1)^n partial_j a_j) dif x^1 and ... and dif x^n.
  $
  In an *interior chart* ($phi(U) subset.eq RR^n$), extend each $a_j$ by zero to all of $RR^n$. Integrating $partial_j a_j$ first in $x^j$ over $(-infinity, infinity)$ by Fubini's theorem gives $0$ for every $j$ by the fundamental theorem of calculus, matching $integral_(partial M) eta = 0$ since $op("supp")(eta) inter partial M = emptyset$.

  In a *boundary chart* ($phi(U) subset.eq H^n = {x_n >= 0}$), extend each $a_j$ by zero to $H^n$. For $1 <= j <= n - 1$, integrating $partial_j a_j$ in $x^j$ over $(-infinity, infinity)$ again gives $0$, whereas for $j = n$, integrating over $[0, infinity)$ gives
  $
    integral_M dif eta &= epsilon integral_(RR^(n-1)) (integral_0^oo partial_n a_n (x', x_n) dif x_n) dif x^1 ... dif x^(n-1) \
      &= -epsilon integral_(RR^(n-1)) a_n (x', 0) dif x^1 ... dif x^(n-1).
  $
  On $partial H^n = {x_n = 0}$, $dif x^n = 0$, so only the $j = n$ term of $eta$ restricts non-trivially:
  $
    eta|_(partial H^n) = (-1)^(n-1) a_n (x', 0) dif x^1 and ... and dif x^(n-1).
  $
  Because the boundary coordinates have orientation sign $epsilon (-1)^n$ by the outward-normal-first rule, we get
  $
    integral_(partial M) eta = epsilon (-1)^n (-1)^(n-1) integral_(RR^(n-1)) a_n (x', 0) dif x^1 ... dif x^(n-1) = -epsilon integral_(RR^(n-1)) a_n (x', 0) dif x^1 ... dif x^(n-1),
  $
  matching $integral_M dif eta$ identically.
  In dimension $1$ these integrals over $RR^0$ are evaluations at the boundary point; the sign above is exactly its sign in the signed sum.

For example, on $[a,b]$ with $a < b$ and its usual orientation, the boundary charts $u = t - a$ and $u = b - t$ have signs $+1$ and $-1$ respectively. The boundary points $a$ and $b$ therefore have signs $-1$ and $+1$, so for a $0$-form $f$ the boundary integral is $f(b) - f(a)$.
]

#example("The planar divergence theorem")[
  On a compact planar region $D subset RR^2$ with smooth boundary, oriented by $dif x and dif y$ and with the induced boundary orientation, take
  $omega = P dif x + Q dif y$. Then $dif omega = (partial_x Q - partial_y P) dif x and dif y$, so Stokes gives Green's
  theorem:
  $
    integral_(partial D) P dif x + Q dif y = integral_D (partial_x Q - partial_y P) dif x dif y.
  $
  Taking $omega = (-y dif x + x dif y) / 2$ gives $dif omega = dif x and dif y$; for the radius-$R$ disk, the boundary integral computes its area $integral_(partial D) omega = pi R^2$ and confirms that the positive orientation is counterclockwise.
] <dg-ex-divergence>

#example("Why compact support is indispensable in Stokes' theorem")[
  On the noncompact $1$-manifold $M = RR$ (which has empty boundary $partial RR = emptyset$), take the smooth $0$-form $omega(x) = arctan x$. Then $omega$ is bounded yet does *not* have compact support, and
  $
    integral_RR dif omega = integral_(-oo)^oo (dif x) / (1 + x^2) = pi != 0 = integral_(partial RR) omega.
  $
  Without compactness of $M$ or compact support of $omega$, boundary terms at infinity need not vanish.
] <dg-ex-stokes-compact-support>

Differential forms organize covariant differentiation and integration without coordinates: pullback carries forms contravariantly along arbitrary smooth maps, $dif$ satisfies $dif^2 = 0$ and commutes with pullback, the Poincar#("\u{00E9}") lemma makes every closed positive-degree form exact on star-shaped domains, and Stokes' theorem equates $integral_M dif omega$ with $integral_(partial M) omega$ for compactly supported forms on oriented manifolds.

#key-idea[
  Alternating covariant tensors ($Omega^bullet (M)$) provide a coordinate-free exterior calculus where $dif^2 = 0$, $dif(f^* omega) = f^* (dif omega)$, and *Stokes' theorem* $integral_M dif omega = integral_(partial M) omega$ generalizes the fundamental theorem of calculus to oriented manifolds with boundary. Because closed forms need not be exact outside star-shaped sets, periods of closed forms detect global topology (Chapter 8); first, however, Chapter 4 asks how to differentiate general vector-valued fields and sections of vector bundles.
]

== Exercises <dg-ch02-sec-exercises>

#exercise("An exactness test")[
  On $RR^2 without {0}$, let $alpha = (-y dif x + x dif y) / (x^2 + y^2)$. Verify directly that $dif alpha = 0$,
  compute its integral around the unit circle, and use the result to prove that
  $alpha$ is not exact. State which hypotheses of the Poincar#("\u{00E9}") lemma fail globally.
] <dg-exer-period>

#exercise("Stokes on a cylinder")[
  For $R, L > 0$, parametrize the cylinder by
  $
    C = {(R cos theta, R sin theta, z) : 0 <= theta <= 2 pi, 0 <= z <= L}
  $
  with outward orientation. For $omega = (1 + z) dif theta$, compute $integral_(partial C) omega$ and $integral_C dif omega$ and
  check Stokes' theorem, including the signs on the top and bottom circles.
] <dg-exer-cylinder>

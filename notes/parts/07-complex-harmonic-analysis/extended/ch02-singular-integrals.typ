#import "/notes/common/template.typ": definition, theorem, lemma, example, exercise, remark, key-idea, proof, proof-sketch, reference-note

= Singular Integrals: One Multiplier and a Wider Theorem <cha-noteB>

== Principal values

A singular-integral kernel may fail to be locally integrable at the origin, so
its convolution is not an ordinary absolutely convergent integral. Symmetric
cancellation can nevertheless define it as a distribution or as a limit in
$L^2$.

#definition("Hilbert transform")[For a smooth rapidly decreasing function on $RR$, define
$ H f(x)=lim_(epsilon -> 0) 1/pi integral_(|y|>epsilon) f(x-y)/y dif y $
when the principal-value limit exists.]

#theorem("Hilbert transform as a Fourier multiplier")[For $f in S(RR)$, the principal-value distribution $upright("PV")(1/(pi x))$ has Fourier transform $-i upright("sgn") xi$. Consequently $H$ extends to an isometry on $L^2(RR)$, with
$ hat(H f)(xi)=-i upright("sgn") xi hat(f)(xi) $
a.e.]

#proof-sketch[
Symmetric truncation cancels the even cosine contribution and gives
$ cal(F)(upright("PV")(1/(pi x)))(xi)=-2i/pi integral_0^infinity sin(2 pi xi x)/x dif x . $
The Dirichlet integral, obtained for example by inserting $e^(-epsilon x)$ and
letting $epsilon ->0$, is $pi/2$ for positive frequency and its negative
for negative frequency. This yields $-i upright("sgn") xi$, so on $S(RR)$ the
operator $H$ acts as the Fourier multiplier with symbol
$m(xi) = -i upright("sgn") xi$ in $L^infinity (RR)$. Since $|m(xi)| = 1$ for all
$xi != 0$ (hence $norm(m)_infinity = 1$), @cha-c06-thm-l2-multiplier gives the
unique bounded extension of $H$ to $L^2(RR)$ with $norm(H f)_2 <= norm(f)_2$,
and Plancherel's theorem (@cha-c05-thm-plancherel-l2) extends the identity
$hat(H f) = m hat(f)$ a.e. to every $f in L^2(RR)$ and gives the isometry
$norm(H f)_2 = norm(f)_2$. The multiplier identity is proved here at the level of
the standard Dirichlet integral; the $L^p$ extension below is a separate theorem.
]

#example("Cancellation makes the principal value meaningful")[When a smooth function $f in S(RR)$ vanishes at $x$, its first-order zero cancels the $1 / y$ singularity: for example, taking $f(t) = t e^(-t^2)$ at $x = 0$ gives the ordinary Lebesgue-integrable integrand $f(-y) / y = -e^(-y^2)$. By contrast, whenever $f(x) != 0$ (such as $f(t) = e^(-t^2)$ at $x = 0$), $abs(f(x - y) / y) >= abs(f(x)) / (2 |y|)$ near $y = 0$, so $integral f(x - y) / y dif y$ is not an ordinary Lebesgue integral there. Subtracting $f(x)$ in a symmetric neighborhood $|y| < R$ yields
$ (f(x-y)-f(x))/y , $
which is bounded near $y=0$ by the mean value theorem, while the subtracted odd term $f(x) / y$ has symmetric principal value zero.]

== Calder#("\u{00F3}")n--Zygmund theory

#definition("Standard convolution kernel")[A kernel $K$ defined for nonzero vectors in $RR^n$ is standard if for constants $C$,
$ |K(x)|<=C|x|^(-n) $
and
$ |K(x-h)-K(x)|<=C|h||x|^(-n-1) $
whenever $abs(h)<=abs(x)/2$, and it has cancellation on spheres:
$ forall r>0, integral_(S^(n-1)) K(r omega) dif omega = 0. $]

#theorem([Calder#("\u{00F3}")n--Zygmund $L^p$ theorem --- cited])[Suppose convolution by the principal-value kernel $K$ defines an operator bounded on $L^2(RR^n)$, and $K$ satisfies the size, smoothness, and cancellation conditions above. Then it is of weak type $(1,1)$ and extends to a bounded operator on $L^p (RR^n)$ for every $1<p<infinity$.]

#reference-note[
This theorem is cited, not proved here. Its proof uses a Calder#("\u{00F3}")n--Zygmund
stopping-time decomposition to obtain the weak $(1,1)$ estimate, interpolation
for $1<p<2$, and duality for $p>2$. See Stroock, MIT RES.18-015, lectures
20--24. The statement above does not include weighted estimates, endpoint
$L^1$-to-$L^1$ boundedness, or the full theory of variable kernels.
]

#example("Riesz transforms")[For $n>=2$, the $j$th Riesz transform has Fourier multiplier
$m_j (xi)=-i xi_j / abs(xi)$ for $xi!=0$ and a principal-value kernel of the form
$c_n x_j / abs(x)^(n+1)$ for a dimensional constant $c_n$. The multiplier has modulus at most $1$, so the $L^2$ bound follows immediately from Plancherel. The kernel has the cancellation and smoothness structure needed for the cited Calder#("\u{00F3}")n--Zygmund theorem, which yields $L^p$ boundedness for $1<p<infinity$.]

#example("A PDE reason singular integrals appear")[If $u$ solves $-Delta u=f$ on $RR^n$, then formally
$ hat(partial_j partial_k u)(xi)=-(xi_j xi_k)/abs(xi)^2 hat(f)(xi) $
for $xi!=0$, since the factors $2 pi$ cancel in the Fourier symbols. The ratio of quadratic symbols is a bounded Fourier multiplier; the corresponding second derivatives are compositions of Riesz transforms. This is the mechanism behind $L^p$ estimates for second derivatives of solutions, under the usual solvability and decay assumptions.]

#remark("Scope of the PDE claim")[The last example is a multiplier calculation, not a full elliptic-regularity theorem: existence of $u$, boundary conditions, low-frequency behavior, and function-space hypotheses must be supplied in a concrete problem.]

#key-idea[There are two distinct layers: Plancherel proves the Hilbert transform's $L^2$ bound from its bounded multiplier, while the Calder#("\u{00F3}")n--Zygmund theorem promotes such bounds to $L^p$ using kernel cancellation and regularity. Neither step justifies unqualified convolution with a nonintegrable kernel.]

#exercise("Multiplier norm")[Use Plancherel to show that the Fourier multiplier with symbol $m(xi)=1_(xi>0)$ is bounded on $L^2(RR)$ with operator norm $1$.] <cha-ex-multiplier-norm>

#exercise("Kernel smoothness")[For $K(x)=x_j / abs(x)^(n+1)$, verify the size and first-derivative bounds in the standard-kernel definition away from the origin, and check its mean over the unit sphere is zero.] <cha-ex-kernel>
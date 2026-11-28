#import "/notes/common/template.typ": definition, theorem, lemma, example, exercise, remark, key-idea, proof, proof-sketch, reference-note

= Fourier Analysis, Spectral Theory, and PDE <cha-noteA>

== Fourier modes as eigenfunctions

By Plancherel and the differentiation rule $hat(partial_j f)(xi)=2 pi i xi_j hat(f)(xi)$,
the Fourier transform is a unitary equivalence that converts every
constant-coefficient differential operator into multiplication by a polynomial.
On the $n$-torus $T^n=RR^n/ZZ^n$, this diagonalization is a discrete
eigenfunction expansion of $Delta$.

#theorem("The Laplacian on the torus")[On $T^n=RR^n/ZZ^n$, the functions $e_k (x)=e^(2 pi i k dot x)$, $k in ZZ^n$, form an orthonormal basis of $L^2(T^n)$ and
$ Delta e_k=-4 pi^2|k|^2 e_k . $
]

#proof[
Orthogonality factors into the one-dimensional circle integrals computed in
Chapter 4. Completeness is the corresponding Fej#("\u{00E9}")r approximation on each
coordinate, or equivalently the product approximate identity. Differentiating
$e_k$ twice in each coordinate gives
$ Delta e_k=sum_j (-4 pi^2 k_j^2)e_k=-4 pi^2|k|^2 e_k . $
]

For $u in L^2(T^n)$, write its Fourier coefficients as $hat(u)(k)$. The heat
equation $partial_t u=Delta u$ becomes the scalar family
$ partial_t hat(u)(k)=-4 pi^2|k|^2hat(u)(k) , $
hence
$ hat(u)(t,k)=e^(-4 pi^2t|k|^2)hat(u)(0,k) . $
For every $t>0$, the factor $e^(-4 pi^2 t|k|^2)$ decays faster than every
inverse power of $|k|$, so termwise differentiated Fourier series converge
absolutely and uniformly, placing $u(t)$ in $C^infinity (T^n)$ even for
$u(0) in L^2(T^n)$. For $t<0$, the factor grows like $e^(4 pi^2|t||k|^2)$, so
backward heat evolution fails to preserve $L^2(T^n)$.

== The Euclidean spectral representation

#theorem("Fourier representation of the Laplacian")[On $L^2(RR^n)$, the Fourier transform is unitary and conjugates the nonnegative self-adjoint operator $-Delta$ with domain $H^2(RR^n)$ to multiplication by $4 pi^2|xi|^2$.]

#proof-sketch[
For Schwartz functions the identity
$ hat(-Delta f)=4 pi^2|xi|^2hat(f) $
follows by integration by parts. The
Schwartz class is a core for the closed operator, and Plancherel extends the
identity to its $H^2$ domain. Multiplication by the real function
$4 pi^2|xi|^2$ on the domain where its product is in $L^2$ is self-adjoint;
unitary conjugation preserves self-adjointness. For each Borel set
$B subset [0, infinity)$, the corresponding spectral projection $E(B) = bold(1)_B (-Delta)$
is multiplication on the Fourier side by the indicator
$bold(1)_({xi : 4 pi^2 |xi|^2 in B}) (xi)$ of the radial preimage of $B$ (arbitrary
non-radial measurable frequency sets, such as $xi > 0$ in one dimension, do not give
spectral projections of $-Delta$).
]

Unitary conjugation transfers the functional calculus directly from
multiplication operators: any bounded Borel function $m$ on $[0,infinity)$
defines a bounded operator $m(-Delta)$ on $L^2(RR^n)$ with Fourier multiplier
$m(4 pi^2|xi|^2)$ and operator norm at most $norm(m)_infinity$.

== Heat, Poisson, and elliptic equations

#example("The heat kernel")[For $t>0$, set
$ G_t (x)=(4 pi t)^(-n/2)e^(-|x|^2/(4t)) . $
Its Fourier transform is $e^(-4 pi^2t|xi|^2)$. Thus the solution of
$partial_t u=Delta u$, $u(0)=f in L^2$, is
$u(t)=G_t*f$ and satisfies $norm(u(t))_2<=norm(f)_2$. The multiplier tends to $1$ pointwise as $t ->0$ and is bounded by $1$, so Plancherel and dominated convergence give $u(t)->f$ in $L^2$.]

#proof[
The transform of the Gaussian follows from the fixed-point calculation and
scaling in Chapter 5. The convolution theorem gives
$ hat(G_t*f)=e^(-4 pi^2t|xi|^2)hat(f) . $
Differentiating this expression in
$t$ verifies the heat equation in the distributional sense, and the multiplier
bound gives contraction. Strong convergence at $t=0$ is dominated convergence
in the squared $L^2$ norm.
]

#example("The Poisson semigroup")[The Poisson extension of boundary data $f in L^2(RR^n)$ has Fourier multiplier
$e^(-2 pi t|xi|)$. Its kernel is
$ P_t (x)=c_n t/(t^2+|x|^2)^((n+1)/2) , $
where $c_n=Gamma((n+1)/2)/pi^((n+1)/2)$ makes the integral $1$. Since
$
  partial_t^2 e^(-2 pi t|xi|) &= 4 pi^2|xi|^2e^(-2 pi t|xi|)
$
and the spatial
Laplacian has symbol $-4 pi^2|xi|^2$, the extension is harmonic in $(x,t)$. For $t>0$, the multiplier is bounded by $1$ and decays exponentially in $|xi|$, so $f mapsto P_t*f$ is an $L^2$ contraction, $P_t*f$ is smooth on $t>0$, and $P_t*f -> f$ in $L^2$ as $t->0^+$.]

#example("An elliptic equation becomes division by a symbol")[For $m>0$, the equation
$ (-Delta+m^2)u=f $
on $RR^n$ is transformed into
$ (4 pi^2|xi|^2+m^2)hat(u)(xi)=hat(f)(xi) . $
Thus
$ hat(u)=hat(f)/(4 pi^2|xi|^2+m^2) . $
The denominator never vanishes, and its reciprocal gains two powers of frequency decay, yielding a bounded map $H^s->H^(s+2)$. The hypothesis $m>0$ removes the zero-frequency singularity: when $m=0$, $1/(4 pi^2|xi|^2)$ blows up at $xi=0$ and fails to define a bounded map $H^s (RR^n)->H^(s+2)(RR^n)$.]

#remark("Where the multiplier method stops")[For a smooth coefficient $a(x)$ that defines a tempered distribution and a Schwartz function $f$, the Fourier transform of $a f$ is the distributional convolution $hat(a) * hat(f)$. In general this is not pointwise multiplication, so the Fourier transform does not diagonalize variable-coefficient operators. Recovering elliptic regularity without constant coefficients requires localized symbol calculus and parametrices (@cha-noteC).]

#heading(level: 2, numbering: none, outlined: false)[Spectral and PDE reading]

Melrose's *Differential Analysis*, #("\u{00A7}")16, develops the bounded self-adjoint
spectral theorem; the Fourier realization above is a concrete unbounded
self-adjoint example, whose domain is stated explicitly. Stroock's
*Topics in Fourier Analysis*, lecture 16, connects Fourier inversion in $RR^n$
with Green functions for elliptic and Poisson equations. The general spectral
theorem and full elliptic regularity are background results, not re-proved here.

#exercise("Heat flow on the circle")[Write the Fourier coefficients of the heat evolution of $f in L^2(RR/ZZ)$ and show that the $L^2$ norm is nonincreasing in time.] <cha-ex-heat-torus>

#exercise("Solve a periodic Poisson equation")[Let $f$ be a mean-zero trigonometric polynomial on $T^n$. Solve $-Delta u=f$ with mean-zero $u$ by giving its Fourier coefficients.] <cha-ex-poisson-torus>

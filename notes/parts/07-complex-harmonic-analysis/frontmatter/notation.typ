#import "/notes/common/template.typ": part-opening, remark
#import "/notes/common/tables.typ": guide-table

#part-opening([Notation and standing hypotheses]) <cha-sec-notation>

The complex chapters use the usual Euclidean topology and orientation on $CC$.
A contour is piecewise $C^1$ and positively oriented when its interior lies to
its left. Integrals over $RR^n$ are Lebesgue integrals. We use Tonelli for
nonnegative integrands, Fubini when absolute integrability has been established,
and dominated convergence with its dominating function stated or clear. These
are local prerequisites, not a second treatment of general measure theory or
$L^p$-space foundations.

#guide-table((
  ([$f'(z)$], [complex derivative at $z$, when it exists]),
  ([$integral_gamma f(z) dif z$], [complex line integral along the oriented, piecewise $C^1$ path $gamma$]),
  ([$upright("Res")_(z=a) f$], [coefficient of $(z-a)^(-1)$ in the Laurent series at $a$]),
  ([$c_k (f)$], [For a 1-periodic function integrable over one period, its Fourier coefficient is
    $
      integral_0^1 f(x) e^(-2 pi i k x) dif x
    $
  ]),
  ([$hat(f)(xi)$], [$integral_(RR^n) f(x) e^(-2 pi i x dot xi) dif x$ for $f in L^1(RR^n)$]),
  ([$S(RR^n)$], [Schwartz functions: smooth functions whose derivatives decay faster than every inverse polynomial]),
  ([$S'(RR^n)$], [continuous linear functionals on $S(RR^n)$, the tempered distributions]),
  ([$H^s (RR^n)$], [tempered distributions with $(1 + 4 pi^2 |xi|^2)^(s/2) hat(u)(xi)$ in $L^2$]),
),
  columns: (1.15fr, 2.85fr),
  header: ([*Symbol*], [*Convention*]),
  size: 9pt,
  ragged: true,
)

#heading(level: 2, numbering: none, outlined: false)[Fourier normalization]

For $f in L^1(RR^n)$ the transform convention is
$ hat(f)(xi) = integral_(RR^n) f(x) e^(-2 pi i x dot xi) dif x , $
with inverse kernel $e^(2 pi i x dot xi)$. There is no extra normalization
factor in either direction; Plancherel gives $norm(f)_2 = norm(hat(f))_2$ for the
extended $L^2$ transform. For $f, g in L^1(RR^n)$, convolution is given almost everywhere by:
$
  (f * g)(x) &= integral f(x-y) g(y) dif y.
$
With this convention, for Schwartz functions and distributionally for tempered distributions,
$ hat(partial_j f)(xi) = 2 pi i xi_j hat(f)(xi) $
and
$ hat(Delta f)(xi) = -4 pi^2 |xi|^2 hat(f)(xi) . $

For Fourier series the circle is $RR/ZZ$ with normalized measure on $[0,1)$,
basis $e_k (x) = e^(2 pi i k x)$, and, for integrable $f$, coefficient
$ c_k (f) = integral_0^1 f(x) e^(-2 pi i k x) dif x . $
Series convergence is
always qualified: pointwise, uniform, or in $L^2$ as stated.

#remark("Status of claims")[A `#proof` is a complete argument for exactly the stated hypotheses. A `#proof-sketch` names an omitted step; a `#reference-note` identifies an invoked theorem and the stronger assumptions under which it is used. Lean blocks show marked declarations from `lean/ComplexHarmonicAnalysis/HolomorphicFunctions.lean`; they verify those declarations, not the corresponding contour or Fourier arguments unless the exact statement is formalized there.]

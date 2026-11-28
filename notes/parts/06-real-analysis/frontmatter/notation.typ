#import "/notes/common/template.typ": part-opening, remark

#part-opening([Notation and Conventions]) <ra-sec-notation>

We write $NN = {0, 1, 2, dots}$ and $RR$ for the real line. Intervals may be
open, closed or half-open. Chapter 4 defines and uses the Riemann integral; in the
measure-theoretic chapters, an integral over an interval is with respect to Lebesgue
measure unless explicitly stated otherwise. The notation $integral$ is shared,
with context determining which theory is intended. The symbols $mu$ and $nu$ denote measures, and
$lambda$ denotes Lebesgue measure on $RR$ or $RR^n$. A property holds _almost
everywhere_ (a.e.) if its exceptional set is contained in a measurable null set.

For a metric space $(X, d)$, $B(x, r) = {y : d(x, y) < r}$ is an open ball,
$overline(B)(x, r) = {y : d(x, y) <= r}$ is the closed ball, and $op("diam")(A) = sup {d(x, y) :
x, y in A}$ for nonempty $A$, with $op("diam")(emptyset) = 0$. Sequences are indexed by $n in NN$. The notation $x_n -> x$ means
ordinary metric convergence; $f_n -> f$ pointwise or uniformly means convergence
in the indicated function space, while a.e. convergence and convergence in
measure are always named explicitly.

For an extended nonnegative quantity we allow $+infinity$. The expression
$integral f dif mu$ is first defined for nonnegative measurable $f$, with values
in $[0, infinity]$; for signed or complex functions it is used only after the
positive/negative or real/imaginary parts are shown integrable. Equality in
$L^p$ means equality of equivalence classes modulo almost-everywhere equality.

#remark("Conventions that matter")[
  "Bounded" for a real-valued function means bounded in absolute value. A
  statement about a sequence of functions distinguishes pointwise convergence
  from uniform convergence. In a theorem involving a finite measure space, the
  finite-measure hypothesis is stated; sigma-finiteness is not silently
  substituted for finiteness.
]

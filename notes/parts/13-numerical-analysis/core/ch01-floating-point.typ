#import "/notes/common/template.typ": (
  corollary, definition, example, exercise, key-idea, lemma, prerequisites,
  proof, proof-sketch, proposition, recall, reference-note, remark, theorem,
)
#import "/notes/common/references.typ": part-ref
#import "/notes/common/tables.typ": guide-table, data-table

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.1fr, 1.85fr, 1.15fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

= Floating-Point Arithmetic <na-unit-floating-point>

On paper, real addition is associative, subtracting two distinct numbers yields a sharp
difference, and the quadratic formula $x = (-b plus.minus sqrt(b^2 - 4 a c)) / (2 a)$
solves every quadratic equation. Yet in standard 64-bit computer arithmetic,
$(10^16 + (-10^16)) + 1$ evaluates to $1$ while $10^16 + ((-10^16) + 1)$ evaluates to $0$.
Worse, applying the textbook quadratic formula to $x^2 + 10^16 x + 1 = 0$ returns $0$ for
the small root whose exact value is close to $-10^(-16)$---a 100% relative error.

Why do exact algebraic laws break down in finite precision, and how can we bound the
error of a multi-step calculation without tracing individual bits? Because a computer
stores only a finite subset of the real numbers, each arithmetic operation rounds its
exact outcome to a nearby representable value. Bounding the cumulative effect requires an
explicit model of rounding, a sharp distinction between local rounding error and
amplification of prior errors by subtraction, and algebraic reformulations that avoid
subtracting nearly equal approximations.

#prerequisites[
  - *Formal Part I and Part VI Core:* Order completeness of $RR$ and absolute-value
    inequalities from Part VI, #part-ref(<ra-u01>, [Chapter 1 (Completeness, Sequences,
    and Series)]), together with mathematical induction from Part I, #part-ref(<co5>,
    [Chapter 5 (Induction, Recursion and Types)]).
  - *Informal intuition (for motivation only):* Binary place-value expansions and basic
    computer arithmetic motivate examples and are never invoked inside Core proofs.
]

#reading-guide((
  (
    [Floating-point representation and rounding models],
    [Higham [H], floating-point arithmetic and the standard model],
    [@na-def-float, @na-def-standard-model],
  ),
  (
    [Exact subtraction and summation error bounds],
    [Higham [H], error analysis, Sterbenz lemma, and compensated summation],
    [@na-lem-sterbenz, @na-thm-sum, @na-def-kahan],
  ),
  (
    [Cancellation and algebraic reformulation],
    [Higham [H], catastrophic cancellation and quadratic roots],
    [@na-ex-sum-order, @na-ex-quadratic],
  ),
))

== Floating-point representation and the rounding model

A fixed-point representation spaces numbers uniformly, so it cannot capture both
astronomical scales such as $10^20$ and microscopic scales such as $10^(-20)$ within 64
bits. Moving the binary point dynamically---scientific notation in base $2$---solves this
dynamic-range problem at the cost of making the spacing between adjacent representable
numbers proportional to their magnitude.

#definition("Floating-point system and unit roundoff")[
  A normalized binary floating-point system $bb(F) = bb(F)(2, p, e_"min", e_"max")$ with
  precision $p >= 1$ and integer exponent bounds $e_"min" <= e_"max"$ consists of $0$, all
  signed *normal numbers*
  $
    (-1)^s (1.b_1 b_2 dots.c b_(p-1))_2 dot 2^e, quad s in {0, 1}, quad b_j in {0, 1},
  $
  with $e_"min" <= e <= e_"max"$, together with (in IEEE arithmetic) *subnormal numbers*
  $(-1)^s (0.b_1 dots.c b_(p-1))_2 dot 2^(e_"min")$ bridging the gap between $0$ and the
  smallest positive normal $2^(e_"min")$. Under *round-to-nearest (ties-to-even)*, the
  *unit roundoff* is $u = 2^(-p)$. When $1$ and its successor are in range, the *machine
  epsilon*---the distance from $1$ to that successor---is $epsilon_"mach" = 2^(1-p) = 2 u$.
  In IEEE binary64, $p = 53$, $e_"min" = -1022$, and $e_"max" = 1023$, giving $u = 2^(-53)$
  and $epsilon_"mach" = 2^(-52)$.
] <na-def-float>

The anatomy of @na-def-float separates three scale boundaries. Below the smallest positive
normal $N_"min" = 2^(e_"min")$, subnormals maintain uniform absolute spacing
$2^(e_"min" - p + 1)$ down to $0$. Below $N_"min"$, results may round to subnormals, to zero, or
back up to $N_"min"$; relative error can exceed $u$. Under IEEE round-to-nearest ties-to-even,
the overflow threshold in magnitude is $N_"max" + 2^(e_"max" - p)$, where
$N_"max" = (2 - 2^(1-p)) dot 2^(e_"max")$ is the largest finite number. Exact magnitudes
strictly between $N_"max"$ and that threshold round back to $N_"max"$. Within each normal
binade $[2^e, 2^(e+1))$, the spacing above $2^e$ is $op("ulp")(2^e) = 2^(e - p + 1)$ (one *unit in the
last place*), so rounding any real number $x$ with $N_"min" <= abs(x) <= N_"max"$ to the
nearest element of $bb(F)$ moves $x$ by at most half an ulp:
$
  abs(op("fl")(x) - x) <= 1/2 dot 2^(e - p + 1) = 2^(-p) dot 2^e <= u abs(x).
$
When $x$ falls exactly halfway between two representable values, ties-to-even chooses the
neighbor whose trailing significand bit $b_(p-1)$ is $0$, eliminating systematic upward
rounding drift.

#example("A toy floating-point system and binary64 spacing")[
  Take the toy system $bb(F)(2, 3, -1, 2)$, which has a 3-bit significand ($p = 3$),
  $u = 2^(-3) = 1/8$, $N_"min" = 2^(-1) = 1/2$, and $N_"max" = (1 + 1/2 + 1/4) dot 2^2 = 7$.
  On $[1, 2)$, the normal numbers are $1, 5/4, 3/2, 7/4$ (spacing $1/4$). The real number
  $x = 11/10$ lies closer to $1$ ($abs(11/10 - 1) = 1/10$) than to $5/4$
  ($abs(11/10 - 5/4) = 3/20$), so $op("fl")(11/10) = 1$ with relative error $1/11 < 1/8 = u$.

  In contrast, the positive subnormals are $1/8, 1/4, 3/8$. For $y = 1/10$, which
  underflows below $N_"min" = 1/2$, the nearest element of $bb(F)$ is $1/8$, incurring
  relative error $abs(1/8 - 1/10)/(1/10) = 1/4 = 2 u$. Likewise, $1/10$ has no exact
  finite representation in any binary system $bb(F)$ because $1/10 = 1/(2 dot 5)$ is
  nonterminating in base $2$. In binary64, the spacing on $[2^52, 2^53)$ is $1$, and on
  $[2^53, 2^54)$---which contains $10^16$---the spacing between adjacent numbers is $2$.
] <na-ex-toy-float>

#data-table(
  (
    ([Toy $bb(F)(2, 3, -1, 2)$], [$3$], [$-1, 2$], [$2^(-3) = 0.125$], [$2^(-2) = 0.25$], [$1/2$], [$7$]),
    ([IEEE binary32], [$24$], [$-126, 127$], [$2^(-24) approx 5.96 times 10^(-8)$], [$2^(-23) approx 1.19 times 10^(-7)$], [$2^(-126)$], [$(2 - 2^(-23)) 2^127$]),
    ([IEEE binary64], [$53$], [$-1022, 1023$], [$2^(-53) approx 1.11 times 10^(-16)$], [$2^(-52) approx 2.22 times 10^(-16)$], [$2^(-1022)$], [$(2 - 2^(-52)) 2^1023$]),
  ),
  columns: (1.3fr, 0.4fr, 0.8fr, 1.4fr, 1.4fr, 0.75fr, 1.15fr),
  header: ([Format], [$p$], [$e_"min", e_"max"$], [Unit roundoff $u$], [Machine $epsilon_"mach"$], [$N_"min"$], [$N_"max"$]),
  size: 8.5pt,
  inset: 4pt,
)

Rather than analyzing IEEE bit rounding case by case for every expression, numerical
error analysis isolates finite, normal arithmetic via a clean algebraic axiom.

#definition("Standard model of floating-point arithmetic")[
  For basic operations $"op" in {+, -, times, div}$ and floating-point operands
  $x, y in bb(F)$, the *standard model* asserts that whenever the exact result
  $x " op " y$ is zero or has magnitude in the finite normal range $[N_"min", N_"max"]$,
  there exists a rounding perturbation $delta$ with $abs(delta) <= u$ such that
  $op("fl")(x " op " y) = (x " op " y)(1 + delta)$:
  $
    forall x, y in bb(F), &forall "op" in {+, -, times, div}, \
    &abs(x " op " y) in {0} union [N_"min", N_"max"] \
    &==> exists delta in RR, (abs(delta) <= u and op("fl")(x " op " y) = (x " op " y)(1 + delta)),
  $
  and similarly $op("fl")(sqrt(x)) = sqrt(x)(1 + delta)$ with $abs(delta) <= u$ whenever
  $x in bb(F)$ is nonnegative and the exact square root is zero or lies in $[N_"min", N_"max"]$.
  The same rounding also satisfies $op("fl")(x " op " y) = (x " op " y) slash (1 + theta)$
  for some $theta in RR$ with $abs(theta) <= u$: the half-ulp error bound also holds
  relative to the rounded result.
] <na-def-standard-model>

Every clause of @na-def-standard-model is load-bearing. Overflow into $plus.minus infinity$,
underflow into subnormals (as in $y = 1/10$ in @na-ex-toy-float), division by zero, `NaN`
propagation, and compiler reassociation of parenthesized operations all violate the
multiplicative factor $1 + delta$ with $abs(delta) <= u$.

#remark("Do not conflate epsilon and unit roundoff")[
  In binary64 the spacing above $1$ is $2^(-52)$, whereas the round-to-nearest
  relative-error bound uses $u = 2^(-53)$. Substituting the former for $u$ doubles every
  standard-model error constant; because software libraries apply names such as `epsilon`,
  `eps`, and `machine_epsilon` inconsistently, any quoted bound requires naming the
  convention.
]

== Forward error, cancellation, and summation

To measure how rounding propagates across an algorithm, we first distinguish absolute and
relative discrepancy.

#definition("Absolute and relative forward error")[
  For an exact target quantity $x in RR$ and a computed approximation $hat(x) in bb(F)$,
  the *absolute forward error* is $abs(hat(x) - x)$. When $x != 0$, the *relative forward
  error* is $abs(hat(x) - x) slash abs(x)$. Near $x = 0$, relative error is undefined or
  unbounded relative to input scale, so practical accuracy checks use a mixed tolerance
  $abs(hat(x) - x) <= tau_"abs" + tau_"rel" abs(x)$.
] <na-def-forward-error>

A widespread misconception attributes *catastrophic cancellation* to rounding during
subtraction. Remarkably, when two floating-point numbers are within a factor of two of
each other, IEEE subtraction introduces zero rounding error.

#lemma("Sterbenz exact subtraction lemma")[
  Let $bb(F)$ be a binary floating-point system of precision $p >= 1$ with subnormals, and
  let $x, y in bb(F)$ satisfy $0 < y/2 <= x <= 2 y$. Then $x - y in bb(F)$, so under
  exact rounding $op("fl")(x - y) = x - y$ with zero rounding error.
] <na-lem-sterbenz>

*Proof strategy.* Either $x$ and $y$ share the same binary exponent, or their exponents
differ by $1$ and $x <= 2 y$ forces the larger number's significand integer to be no
larger than the smaller's. In both cases $x - y$ is an integer multiple of the smaller
number's ulp with fewer than $2^p$ units, so it fits in $bb(F)$ without rounding.

#proof[
  Without loss of generality assume $0 < y <= x <= 2 y$ (otherwise negate and swap $x$ and
  $y$). Write $x = m_x dot 2^(e_x - p + 1)$ and $y = m_y dot 2^(e_y - p + 1)$ with integers
  $0 < m_x, m_y < 2^p$ and exponents $e_x, e_y >= e_"min"$ (where $m >= 2^(p-1)$ whenever
  a number is normal, and $e = e_"min"$ if subnormal). Because $y <= x <= 2 y$, the
  exponents satisfy $e_y <= e_x <= e_y + 1$.

  If $e_x = e_y$, then $x - y = (m_x - m_y) dot 2^(e_y - p + 1)$ with integer
  $0 <= m_x - m_y < 2^p$, which belongs to $bb(F)$ directly (normalized by shifting left if
  $m_x - m_y > 0$ and $e_y > e_"min"$, or exact zero/subnormal when $e_y = e_"min"$).

  If $e_x = e_y + 1$, then $x = 2 m_x dot 2^(e_y - p + 1)$. The hypothesis $x <= 2 y$ gives
  $2 m_x <= 2 m_y$, so $m_x <= m_y$. Consequently
  $x - y = (2 m_x - m_y) dot 2^(e_y - p + 1)$ satisfies $0 <= 2 m_x - m_y <= m_x < 2^p$.
  Being an integer multiple of $2^(e_y - p + 1)$ strictly below $2^p dot 2^(e_y - p + 1)$,
  the difference $x - y$ lies exactly in $bb(F)$.
]

If subtraction itself introduces *no* rounding error when $y/2 <= x <= 2 y$, why is
subtracting nearly equal numbers dangerous? If the stored approximations are
$hat(a) = a(1 + delta_1)$ and $hat(b) = b(1 + delta_2)$ and their subtraction is exact,
the relative discrepancy for $a != b$ is:
$
  (op("fl")(hat(a) - hat(b)) - (a - b)) / (a - b) = (a delta_1 - b delta_2) / (a - b),
$
so the worst-case amplification of $max(abs(delta_1), abs(delta_2))$ is
$(abs(a) + abs(b)) slash abs(a - b)$ even when the subtraction is exact by
@na-lem-sterbenz. Correlated errors can be smaller: if $delta_1 = delta_2$, the
relative output perturbation equals that common value.

#definition("Catastrophic cancellation")[
  *Catastrophic cancellation* is the loss of relative accuracy that occurs when
  subtracting two approximations $hat(a) = a(1 + delta_1)$ and $hat(b) = b(1 + delta_2)$
  whose exact values satisfy $abs(a - b) << abs(a) + abs(b)$. Even when
  $op("fl")(hat(a) - hat(b)) = hat(a) - hat(b)$ exactly, the relative forward error
  can be as large as $(abs(a) + abs(b)) slash abs(a - b)$ times
  $max(abs(delta_1), abs(delta_2))$, obscuring the accurate digits of the difference.
] <na-def-cancellation>

Across multi-step algorithms such as inner products and matrix factorizations, products of
factors $(1 + delta_j)^(plus.minus 1)$ accumulate repeatedly. The next lemma packages them
cleanly into a single relative bound $gamma_k$.

#lemma("Gamma accumulation bound")[
  Suppose $abs(delta_j) <= u$ and $rho_j in {-1, +1}$ for $j = 1, dots.c, k$, and assume
  $k u < 1$. Then there exists $theta_k in RR$ such that
  $
    product_(j=1)^k (1 + delta_j)^(rho_j) = 1 + theta_k, quad abs(theta_k) <= gamma_k := (k u) / (1 - k u).
  $
] <na-lem-gamma>

*Proof strategy.* Proceed by induction on $k$, checking both $rho_k = +1$ (multiplying by
$1 + delta_k$) and $rho_k = -1$ (dividing by $1 + delta_k$). In both branches the quadratic
$u^2$ term cancels or strengthens the denominator from $1 - (k-1)u$ to $1 - k u$.

#proof[
  We induct on $k >= 1$. For $k = 1$, if $rho_1 = +1$ then
  $
    abs(theta_1) = abs(delta_1) <= u <= u/(1 - u) = gamma_1;
  $
  if $rho_1 = -1$ then $(1 + delta_1)^(-1) - 1 = -delta_1 / (1 + delta_1)$, whose magnitude
  is at most $u / (1 - u) = gamma_1$ since $u < 1$.

  Suppose the claim holds for $k - 1$ with $k u < 1$, so $(k-1)u < 1$ as well and
  $product_(j=1)^(k-1) (1 + delta_j)^(rho_j) = 1 + theta_(k-1)$ with
  $abs(theta_(k-1)) <= gamma_(k-1)$. If $rho_k = +1$, then
  $theta_k = theta_(k-1) + delta_k + theta_(k-1) delta_k$ satisfies
  $
    abs(theta_k) &<= gamma_(k-1)(1 + u) + u \
                 &= ((k-1)u (1 + u) + u (1 - (k-1)u)) / (1 - (k-1)u) \
                 &= (k u) / (1 - (k-1)u) <= (k u) / (1 - k u) = gamma_k.
  $
  If $rho_k = -1$, then $1 + theta_k = (1 + theta_(k-1))/(1 + delta_k)$ gives
  $theta_k = (theta_(k-1) - delta_k)/(1 + delta_k)$, so
  $
    abs(theta_k) &<= (gamma_(k-1) + u) / (1 - u) \
                 &= ((k-1)u + u - (k-1)u^2) / ((1 - (k-1)u)(1 - u)) \
                 &= (k u - (k-1)u^2) / (1 - k u + (k-1)u^2) <= (k u) / (1 - k u) = gamma_k.
  $
  In both cases the bound closes for $k$.
]

We now establish the fundamental backward and forward bound for sequential summation. Note
carefully that the condition $(n-1)u < 1$ is strictly required so $gamma_(n-1)$ stays
positive and well-defined.

#theorem("Sequential summation error bound")[
  Suppose $hat(s)$ is obtained by summing $n >= 1$ floating-point inputs
  $x_1, dots.c, x_n in bb(F)$ sequentially from left to right, every intermediate result
  lies in the standard model (@na-def-standard-model), and $(n-1)u < 1$. Then
  $
    abs(hat(s) - sum_(i=1)^n x_i) <= gamma_(n-1) sum_(i=1)^n abs(x_i), quad gamma_k = (k u)/(1-k u).
  $
  The bound is a worst-case guarantee, not a prediction that every sum attains it.
] <na-thm-sum>

*Proof strategy.* Write the left-to-right recurrence $s_k = (s_(k-1) + x_k)(1 + delta_k)$
and unroll it by induction on $n$ to express $hat(s) = s_n$ as a perturbed sum
$sum_(i=1)^n x_i (1 + theta_i)$ where each $x_i$ collects at most $n - 1$ rounding
factors. Applying @na-lem-gamma to each $theta_i$ and taking absolute values gives the
$ell^1$-norm bound.

#proof[
  Set $s_1 = x_1$ and $s_k = op("fl")(s_(k-1) + x_k) = (s_(k-1) + x_k)(1 + delta_k)$ for
  $k = 2, dots.c, n$, where $abs(delta_k) <= u$ by @na-def-standard-model. We show by
  induction on $k >= 1$ that
  $
    s_k = x_1 product_(j=2)^k (1 + delta_j) + sum_(i=2)^k x_i product_(j=i)^k (1 + delta_j).
  $
  For $k = 1$, the empty product equals $1$ and the empty sum equals $0$, giving
  $s_1 = x_1$. Assuming the identity at $k - 1$, multiplying $s_(k-1) + x_k$ by
  $(1 + delta_k)$ multiplies each existing term by $1 + delta_k$ (extending its upper
  product limit from $k - 1$ to $k$) and contributes the new term $x_k (1 + delta_k)$,
  completing the induction.

  At $k = n$, the input $x_1$ carries $n - 1$ factors and each $x_i$ ($i >= 2$) carries
  $n - i + 1 <= n - 1$ factors. Because $(n - 1) u < 1$, @na-lem-gamma guarantees
  $abs(theta_i) <= gamma_(n - 1)$ for every $i = 1, dots.c, n$, where
  $hat(s) = sum_(i=1)^n x_i (1 + theta_i)$. Subtracting the exact sum and applying the
  triangle inequality yields
  $
    abs(hat(s) - sum_(i=1)^n x_i) = abs(sum_(i=1)^n x_i theta_i) <= sum_(i=1)^n abs(x_i) abs(theta_i) <= gamma_(n-1) sum_(i=1)^n abs(x_i).
  $
  Notice that the proof breaks down if any intermediate sum overflows or enters the
  subnormal zone outside @na-def-standard-model.
]

Dividing the bound in @na-thm-sum by $abs(sum_(i=1)^n x_i)$ (when nonzero) produces a
*relative* forward error bound with conditioning factor
$
  kappa_("sum")(x) = (sum_(i=1)^n abs(x_i)) / abs(sum_(i=1)^n x_i).
$
Whenever positive and negative summands nearly cancel, this ratio grows arbitrarily
large while the *backward* error---perturbing each $x_i$ to $x_i (1 + theta_i)$ with
$abs(theta_i) <= gamma_(n-1)$---stays tiny.

#example("Associativity is a real-arithmetic law, not a floating-point law")[
  In binary64, the spacing between adjacent numbers near $10^16$ is $2$, so `1e16 + 1`
  lies halfway between $10^16$ and $10^16 + 2$. Under round-to-nearest ties-to-even,
  `1e16 + 1` rounds to the even significand `1e16`, and similarly `-1e16 + 1` rounds to
  `-1e16`. Thus $(10^16 + (-10^16)) + 1 = 0 + 1 = 1$ when evaluated left-to-right, whereas
  $10^16 + ((-10^16) + 1) = 10^16 + (-10^16) = 0$ under right-to-left parenthesization,
  even though both equal $1$ in $RR$. Here @na-thm-sum bounds the discrepancy by
  $gamma_2 (2 dot 10^16 + 1) approx 4.44$, cleanly containing the observed $O(1)$ error of
  $1$ (reproduced by `notes/parts/13-numerical-analysis/examples/reproducible.py`).
] <na-ex-sum-order>

When summing many terms without extreme cancellation of the leading magnitudes,
*compensated summation* reduces the error bound from $O(n u)$ to $O(u + n u^2)$ by
explicitly recovering the low-order bits lost in each addition via @na-lem-sterbenz.

#definition("Kahan compensated summation")[
  Given $x_1, dots.c, x_n in bb(F)$, initialize $s = 0$ and compensation $c = 0$. For
  $i = 1, dots.c, n$, compute sequentially in $bb(F)$:
  $
    y = x_i - c, quad t = s + y, quad c = (t - s) - y, quad s = t.
  $
  Here $t - s$ recovers the rounded high-order change without rounding error whenever
  $abs(y) <= abs(s)$ (via @na-lem-sterbenz), so $c = (t - s) - y approx t - (s + y)$
  stores the negative of the omitted low-order rounding error $(s + y) - t$; forming
  $y = x_(i+1) - c$ at step $i + 1$ then adds $-c approx (s + y) - t$ back into the
  running sum.
] <na-def-kahan>

#example("Compensated summation on an adverse summation order")[
  Apply @na-def-kahan in binary64 to the poorly ordered list $(10^16, 1, -10^16)$:
  + *Step 1 ($x_1 = 10^16$):* $y = 10^16$, $t = 10^16$, $c = 0$, $s = 10^16$.
  + *Step 2 ($x_2 = 1$):* $y = 1$, $t = op("fl")(10^16 + 1) = 10^16$. Now
    $t - s = 10^16 - 10^16 = 0$, so $c = 0 - 1 = -1 = t - (s + y)$ stores the negative
    of the omitted unit $+1$, and $s = 10^16$.
  + *Step 3 ($x_3 = -10^16$):* Taking $y = op("fl")(x_3 - c) = op("fl")(-10^16 + 1) = -10^16$
    attempts to add $-c = +1$ back in, yet here $x_3 = -10^16$ dominates $+1$, so $y$
    loses the compensation again! In contrast, on
    $(1, 10^(-16), 10^(-16), dots.c)$ where one large term is followed by many small
    addends of fixed sign, $c$ preserves every $10^(-16)$ contribution until it accumulates
    above $u$, achieving $O(u)$ final accuracy even for millions of terms.
  Notice how this contrast reveals the exact scope of Kahan summation: it eliminates
  *addition-rounding accumulation* across many terms, not catastrophic cancellation of a
  giant negative term cancelling $s$ after an earlier rounding loss.
] <na-ex-kahan>

== Algebraic reformulation to avoid cancellation

Even when input data are exact, an algebraically valid formula can trigger catastrophic
cancellation inside an intermediate step. Rewriting the expression so that additions
combine like-signed quantities---or using algebraic identities that eliminate differences of
nearly equal expressions---restores full relative accuracy.

#example("Cancellation in the quadratic formula")[
  The polynomial $x^2 + 10^16 x + 1$ has one large root near $-10^16$ and a
  well-conditioned small root near $-10^(-16)$. The textbook formula
  $(-b + sqrt(b^2 - 4 a c))/(2 a)$ is algebraically exact, but for $a = 1$, $b = 10^16$,
  $c = 1$ the ratio $4 a c / b^2 = 4 dot 10^(-32)$ lies far below $u = 2^(-53)$, so in
  binary64 subtracting $4 a c$ from the rounded $b^2$ leaves that rounded value unchanged.
  Its square root rounds to $b$, so $-b + b$ returns $0$ (100% relative error).

  To evaluate both real roots stably for $a != 0$: if $b = 0$ and $-c/a >= 0$, set
  $x = plus.minus sqrt(-c/a)$ directly (a repeated zero root if $c = 0$, and no real roots
  if $-c/a < 0$). When $b != 0$ and $b^2 - 4 a c >= 0$, compute the like-signed auxiliary
  term
  $
    q = -1/2 (b + op("sign")(b) sqrt(b^2 - 4 a c)),
  $
  which avoids cancellation in the final addition, giving the large root $x_1 = q / a$;
  apply Vieta's product relation $x_1 x_2 = c / a$ to recover the small root via
  $x_2 = c / q$. Near a repeated root the discriminant can still be sensitive to rounding,
  and extreme magnitudes can require scaling. On this example the formula gives $q = -10^16$,
  $x_1 = -10^16$, and $x_2 = -10^(-16)$ to working precision. Because the small root itself is insensitive to
  coefficient perturbations, the original 100% failure came solely from an unstable
  evaluation formula.
] <na-ex-quadratic>

Similar cancellation traps appear across elementary functions whenever two large terms
differ slightly.

#example("Eliminating cancellation by algebraic identities")[
  - *Difference of square roots:* Evaluating $f(x) = sqrt(x + 1) - sqrt(x)$ at $x = 10^16$
    directly in binary64 rounds $x + 1$ to $x$, returning $0$ instead of the true value
    $approx 5 times 10^(-9)$. Rationalizing the numerator via
    $
      sqrt(x + 1) - sqrt(x) = 1 / (sqrt(x + 1) + sqrt(x))
    $
    replaces subtraction by addition of positive quantities and achieves $O(u)$ relative
    accuracy for all $x >= 0$.
  - *Half-angle identity near zero:* Computing $1 - cos(theta)$ for $abs(theta) = 10^(-8)$
    rounds $cos(theta)$ to $1$ in binary64, returning $0$ instead of
    $theta^2/2 = 5 times 10^(-17)$. Rewriting $1 - cos(theta) = 2 sin^2(theta/2)$
    eliminates cancellation down to the underflow threshold.
] <na-ex-identities>

Returning to the opening questions, finite-precision arithmetic replaces real algebraic
laws with rounded operations governed by @na-def-standard-model inside the finite normal
range: @na-lem-sterbenz proves that subtraction of close numbers is exact itself, while
@na-def-cancellation and @na-thm-sum explain why prior rounding errors amplify relative
error under subtraction---and why algebraic reformulation restores accuracy.

#key-idea[
  The standard floating-point model (@na-def-standard-model) isolates local rounding errors
  of size at most $u$ in the normal range, enabling exact inductive bounds such as
  @na-lem-gamma and @na-thm-sum; large forward errors occur when subtraction of nearly
  equal approximations amplifies earlier perturbations by $(abs(a) + abs(b)) slash abs(a - b)$.
  Chapter 2 builds on this arithmetic layer to separate problem sensitivity from
  algorithm stability.
]

#reference-note[
  The floating-point model, unit roundoff convention, Sterbenz's lemma, gamma-factor
  bounds, sequential summation, Kahan compensation, and cancellation examples follow
  Higham [H] (floating-point arithmetic, summation, and accuracy of elementary
  evaluations); see `textbook/part13/SOURCES.md` for verified bibliographic
  metadata. Every proof in this chapter is complete and self-contained under the standard
  model.
]

== Exercises

#exercise("1.1 * \u{2014} Summation bound")[
  For binary64, take $n=1000$. Estimate $gamma_(n-1)$ using $u=2^(-53)$. Is the theorem a relative error bound independent of the signs and magnitudes of the $x_i$? Explain.
] <na-ex-1-1>

#exercise("1.2 \u{2014} Reproduce the unstable root")[
  Run the quadratic example. Verify that the stable pair of roots has product 1 to the displayed precision. Explain why this check does not prove the stable algorithm is backward stable for every quadratic.
] <na-ex-1-2>

#exercise("1.3 R \u{2014} Order matters")[
  Run the associativity example, then repeat with `1e16`, `-1e16`, and `1.0` as separately stored variables. State the exact real sum and both computed values.
] <na-ex-1-3>

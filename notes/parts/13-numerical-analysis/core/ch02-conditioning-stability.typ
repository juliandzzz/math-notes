#import "/notes/common/template.typ": (
  corollary, definition, example, exercise, key-idea, lemma, prerequisites,
  proof, proof-sketch, proposition, recall, reference-note, remark, theorem,
)
#import "/notes/common/references.typ": part-ref
#import "/notes/common/tables.typ": guide-table

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.1fr, 1.85fr, 1.15fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

= Conditioning, Stability, and Backward Error <na-unit-conditioning>

Suppose a linear solver returns an approximate solution $hat(x)$ to $A x = b$ whose
residual $r = b - A hat(x)$ satisfies $norm(r) = 10^(-14)$---nearly the limit of 64-bit
arithmetic. Does that small residual guarantee that $hat(x)$ matches the exact solution
$x$ to 14 digits? Not at all: for a nearly singular $2 times 2$ matrix whose determinant
is $epsilon = 10^(-12)$, a tiny residual of $10^(-14)$ can hide a solution error of size
$10^(-2)$ or larger. Conversely, two algorithms can be algebraically equivalent on
paper---such as solving a least-squares problem via the normal equations $A^T A x = A^T b$
versus orthogonal reflections---yet one fails completely on problems where the other
achieves full accuracy.

Resolving both paradoxes requires separating two distinct mathematical concepts:
*conditioning*, an intrinsic sensitivity property of the exact problem map $d |-> F(d)$,
and *stability*, a property of the finite-precision algorithm used to evaluate $F$.
Without this separation, we cannot tell whether a large forward error came from an
inherently sensitive problem or from a defective numerical method.

#prerequisites[
  - *Formal Part XIII Core:* Floating-point standard model and unit roundoff $u$
    (@na-def-float, @na-def-standard-model) and cancellation (@na-def-cancellation).
  - *Formal Part IV and Part VI Core:* Vector norms, operator norms, and
    finite-dimensional completeness from Part VI, #part-ref(<co4-u4-def-norm>,
    [Chapter 8 (Functional Analysis)]); *Fr#("\u{00E9}")chet differentiability and multivariable
    derivatives from Part VI, #part-ref(<ra-u03-sec-multivariable>, [Chapter 3
    (multivariable differentiation)])* (#part-ref(<ra-u03-def-frechet>, [Fr#("\u{00E9}")chet
    derivative])); and linear operators, transposes, and invertibility from Part IV,
    #part-ref(<co3-unit-operators>, [Chapter 5 (Linear Operators and Structure)]).
  - *Informal intuition (for motivation only):* Linear system solving, directional
    derivatives, and least-squares projection.
]

#reading-guide((
  (
    [Induced matrix norms and Neumann perturbations],
    [Higham [H], matrix norms; Trefethen and Bau [TB], vector and matrix norms],
    [@na-def-matrix-norm, @na-lem-neumann],
  ),
  (
    [Condition number and linear-system sensitivity],
    [Trefethen and Bau [TB], conditioning; Higham [H], linear-system perturbation bounds],
    [@na-def-condition, @na-prop-residual, @na-thm-linear-perturbation],
  ),
  (
    [Backward error, backward stability, and normal equations],
    [Higham [H], backward error and Rigal--Gaches; Trefethen and Bau [TB], stability],
    [@na-def-backward, @na-prop-rigal-gaches, @na-thm-condition-stability],
  ),
))

== Vector and induced matrix norms

Measuring the size of vector inputs and matrix perturbations requires compatible vector
and matrix norms so that matrix-vector and matrix-matrix products obey clean
multiplicative inequalities.

#recall("Norms and operator norms")[
  From Part VI, #part-ref(<co4-u4-def-norm>, [Chapter 8]), a norm on $RR^n$ satisfies
  positivity, homogeneity, and the triangle inequality; on finite-dimensional $RR^n$ all
  norms are equivalent and complete. For a linear map $A : RR^n -> RR^m$,
  #part-ref(<co4-u4-def-bounded>, [Part VI, Chapter 8]) defines the induced operator norm
  as the supremum of $norm(A x)$ over unit vectors $x$.
]

#definition("Induced matrix norm and standard norms")[
  Given vector norms $norm(dot)$ on $RR^n$ and $RR^m$, the *induced matrix norm* of
  $A in RR^(m times n)$ is
  $
    norm(A) = sup_(x != 0) norm(A x) / norm(x) = max_(norm(x) = 1) norm(A x).
  $
  By construction it satisfies *consistency* ($norm(A x) <= norm(A) norm(x)$) and
  *submultiplicativity* ($norm(A B) <= norm(A) norm(B)$). For square $A in RR^(n times n)$,
  the standard $1$-, $infinity$-, and $2$-norms are
  $
    norm(A)_1 = max_(1 <= j <= n) sum_(i=1)^n abs(a_(i j)), quad norm(A)_infinity = max_(1 <= i <= n) sum_(j=1)^n abs(a_(i j)), quad norm(A)_2 = sqrt(rho(A^T A)),
  $
  where $rho(B)$ is the maximum modulus of the eigenvalues of $B$. The *Frobenius norm*
  $norm(A)_F = (sum_(i,j) abs(a_(i j))^2)^(1/2)$ is submultiplicative and compatible with
  the Euclidean vector norm, but is not an induced norm for $n >= 2$ because
  $norm(I_n)_F = sqrt(n) != 1$.
] <na-def-matrix-norm>

#example("Computing matrix norms on a 2x2 matrix")[
  Let $A = mat(1, -2; 3, 0)$. Its maximum column sum is $norm(A)_1 = max(1 + 3, 2 + 0) = 4$,
  its maximum row sum is $norm(A)_infinity = max(1 + 2, 3 + 0) = 3$, and its Frobenius norm
  is $norm(A)_F = sqrt(1 + 4 + 9 + 0) = sqrt(14) approx 3.742$. For the 2-norm,
  $A^T A = mat(10, -2; -2, 4)$ has characteristic polynomial $lambda^2 - 14 lambda + 36 = 0$,
  giving $lambda_"max" = 7 + sqrt(13)$ and $norm(A)_2 = sqrt(7 + sqrt(13)) approx 3.257$.
  Notice that $norm(A)_2 <= norm(A)_F <= sqrt(2) norm(A)_2$, while on the identity
  $norm(I_2)_F = sqrt(2) != 1 = norm(I_2)_2$, showing directly that $norm(dot)_F$ is not
  induced by any vector norm.
] <na-ex-matrix-norms>

== Conditioning is a property of the problem

Informally, a problem is well-conditioned if small relative changes in its data cause only
small relative changes in its exact solution. To make this precise for general nonlinear
maps $F$, we recall multivariable Fr#("\u{00E9}")chet differentiation.

#recall("Fr\u{00E9}chet derivative and Jacobian")[
  In Part VI, #part-ref(<ra-u03-sec-multivariable>, [Chapter 3 (multivariable
  differentiation)]) (#part-ref(<ra-u03-def-frechet>, [definition of Fr#("\u{00E9}")chet
  derivative])), a map $F : U subset.eq RR^p -> RR^q$ is *Fr#("\u{00E9}")chet differentiable* at
  $d in U$ if there is a linear map $D F(d) : RR^p -> RR^q$ satisfying
  $norm(F(d + h) - F(d) - D F(d) h) = o(norm(h))$ as $h -> 0$.
]

#definition("Condition number")[
  Let $F : U subset.eq RR^p -> RR^q$, with $U$ open, map input data $d$ to an exact output $y = F(d)$. At
  a point where $F$ is Fr#("\u{00E9}")chet differentiable, the *absolute condition number* is
  $hat(kappa)_F (d) = norm(D F(d))$. When $d != 0$ and $F(d) != 0$, the *normwise relative
  condition number* is
  $
    kappa_F (d) = (norm(d) / norm(F(d))) norm(D F(d)).
  $
  Equivalently,
  $
    kappa_F (d) = lim_(epsilon -> 0^+) sup_(0 < norm(delta d) <= epsilon norm(d)) (norm(F(d + delta d) - F(d)) / norm(F(d))) / (norm(delta d) / norm(d)).
  $
  Here $norm(D F(d))$ is the operator norm induced by the chosen input and output norms,
  measuring first-order relative output sensitivity to relative input perturbations.
  Changing the norms or switching to componentwise relative perturbations changes
  $kappa_F (d)$, and if $d = 0$ or $F(d) = 0$ one must use $hat(kappa)_F (d)$ or mixed
  scaling.
] <na-def-condition>

#example("Conditioning of scalar subtraction and evaluation")[
  Consider subtraction $F(a, b) = a - b$ on $RR^2$ equipped with the $infinity$-norm
  $norm((a, b))_infinity = max(abs(a), abs(b))$. Since $F$ is linear,
  $D F(a, b)(delta a, delta b) = delta a - delta b$, giving operator norm
  $norm(D F(a, b)) = 2$. Whenever $a != b$, @na-def-condition gives
  $
    kappa_F (a, b) = (2 max(abs(a), abs(b))) / abs(a - b).
  $
  Notice how this matches @na-def-cancellation in Chapter 1: subtraction is intrinsically
  ill-conditioned whenever $abs(a - b) << max(abs(a), abs(b))$, regardless of what
  algorithm evaluates it. Similarly, for $g(x) = x - 1$, $kappa_g (x) = abs(x) / abs(x - 1)$
  blows up near $x = 1$.
] <na-ex-subtraction-cond>

For linear systems $A x = b$, sensitivity of the solution $x = A^(-1) b$ is governed by the
matrix condition number.

#definition("Matrix condition number")[
  For an invertible matrix $A in RR^(n times n)$ and an induced matrix norm $norm(dot)$, the
  *condition number* of $A$ is
  $
    kappa(A) = norm(A) norm(A^(-1)).
  $
  By convention $kappa(A) = infinity$ if $A$ is singular. Since
  $1 = norm(I) <= norm(A) norm(A^(-1))$, we always have $kappa(A) >= 1$; in the 2-norm,
  orthogonal matrices satisfy $kappa_2(Q) = 1$.
] <na-def-matrix-cond>

For a nonsingular linear system $A x = b$ with fixed $A$, the solution map
$b |-> A^(-1) b$ has Fr#("\u{00E9}")chet derivative $A^(-1)$, so its relative condition number at
$b != 0$ satisfies $(norm(A^(-1)) norm(b))/norm(x) <= norm(A) norm(A^(-1)) = kappa(A)$
because $norm(b) = norm(A x) <= norm(A) norm(x)$. This immediately yields our first
rigorous link between the residual $r = b - A hat(x)$ and the forward error $x - hat(x)$.

#proposition("Residual and forward error")[
  Let $A x = b$ with nonsingular $A$ and $b != 0$, and let $hat(x)$ have residual
  $r = b - A hat(x)$. Then in any vector norm and its induced matrix norm,
  $
    norm(x - hat(x)) / norm(x) <= kappa(A) norm(r) / norm(b).
  $
] <na-prop-residual>

#proof[
  Nonsingularity gives $x - hat(x) = A^(-1) r$, so consistency of the induced norm
  (@na-def-matrix-norm) yields $norm(x - hat(x)) <= norm(A^(-1)) norm(r)$ and
  $norm(b) = norm(A x) <= norm(A) norm(x)$. Since $b != 0$ forces $x != 0$, dividing by
  $norm(x)$ and using $1/norm(x) <= norm(A)/norm(b)$ gives
  $
    norm(x - hat(x)) / norm(x) <= norm(A) norm(A^(-1)) norm(r) / norm(b) = kappa(A) norm(r) / norm(b).
  $
]

What if the matrix $A$ itself is perturbed alongside $b$, as happens inside every linear
solver that rounds matrix entries? To handle $(A + delta A) hat(x) = b + delta b$
rigorously, we first prove the Neumann perturbation lemma, which guarantees invertibility
of small perturbations of the identity.

#lemma("Neumann perturbation lemma")[
  Let $E in RR^(n times n)$ satisfy $norm(E) < 1$ in an induced matrix norm. Then $I + E$
  is invertible, and
  $
    (I + E)^(-1) = sum_(k=0)^infinity (-E)^k, quad norm((I + E)^(-1)) <= 1 / (1 - norm(E)).
  $
] <na-lem-neumann>

*Proof strategy.* Show that the Neumann partial sums form a Cauchy sequence in the
complete finite-dimensional space $RR^(n times n)$ using submultiplicativity
$norm(E^k) <= norm(E)^k$, then pass to the limit in $(I + E) S_m = I - (-E)^(m+1)$.

#proof[
  Set $S_m = sum_(k=0)^m (-E)^k$. For $m > l$, submultiplicativity gives
  $
    norm(S_m - S_l) <= sum_(k=l+1)^m norm(E)^k <= norm(E)^(l+1) / (1 - norm(E)) -> 0
  $
  as $l -> infinity$ since $norm(E) < 1$. Because $RR^(n times n)$ is finite-dimensional and
  complete (#part-ref(<co4-u4-prop-finite-dim>, [Part VI, Chapter 8])), $(S_m)$ converges
  to a matrix $S$. Passing to the limit in $(I + E) S_m = S_m (I + E) = I - (-E)^(m+1)$
  using $norm(E)^(m+1) -> 0$ yields $(I + E) S = S(I + E) = I$, so $S = (I + E)^(-1)$.
  Finally, the triangle inequality on $S_m$ gives
  $
    norm(S) <= sum_(k=0)^infinity norm(E)^k = 1 / (1 - norm(E)).
  $
]

Factoring $A + delta A = A(I + A^(-1) delta A)$ and applying @na-lem-neumann produces the
general linear-system perturbation theorem.

#theorem("Linear-system perturbation bound")[
  Let $A x = b$ with nonsingular $A$ and $b != 0$. Suppose perturbations $delta A, delta b$
  satisfy $norm(delta A) <= epsilon_A norm(A)$ and $norm(delta b) <= epsilon_b norm(b)$ with
  $kappa(A) epsilon_A < 1$. Then $A + delta A$ is invertible, and the solution $hat(x)$ of
  $(A + delta A) hat(x) = b + delta b$ satisfies
  $
    norm(hat(x) - x) / norm(x) <= kappa(A) / (1 - kappa(A) epsilon_A) (epsilon_A + epsilon_b).
  $
] <na-thm-linear-perturbation>

*Proof strategy.* Invert $I + A^(-1) delta A$ by @na-lem-neumann and take norms in
$(A + delta A)(hat(x) - x) = delta b - delta A x$.

#proof[
  Set $E = A^(-1) delta A$. Then $norm(E) <= norm(A^(-1)) norm(delta A) <= kappa(A) epsilon_A < 1$,
  so @na-lem-neumann shows $I + E$ is invertible with
  $norm((I + E)^(-1)) <= 1/(1 - kappa(A) epsilon_A)$. Hence $A + delta A = A(I + E)$ is
  invertible and $norm((A + delta A)^(-1)) <= norm(A^(-1)) / (1 - kappa(A) epsilon_A)$.
  Subtracting $A x = b$ from $(A + delta A) hat(x) = b + delta b$ gives
  $(A + delta A)(hat(x) - x) = delta b - delta A x$, so
  $
    norm(hat(x) - x) <= norm(A^(-1)) / (1 - kappa(A) epsilon_A) (norm(delta b) + norm(delta A) norm(x)).
  $
  Using $norm(delta b) <= epsilon_b norm(b) <= epsilon_b norm(A) norm(x)$ and
  $norm(delta A) <= epsilon_A norm(A)$, dividing by $norm(x) != 0$ gives the stated bound.
]

#example("A tiny residual can coexist with a large forward error")[
  Consider $A = mat(1, 1; 1, 1 + epsilon)$ with $0 < epsilon < 1$ and
  $b = (2, 2 + epsilon)^T$, whose exact solution is $x = (1, 1)^T$. Explicitly,
  $det(A) = epsilon$ and
  $
    A^(-1) = 1/epsilon mat(1 + epsilon, -1; -1, 1),
  $
  giving $norm(A)_infinity = 2 + abs(epsilon)$,
  $norm(A^(-1))_infinity = (2 + abs(epsilon))/abs(epsilon)$, and
  $
    kappa_infinity (A) = (2 + abs(epsilon))^2 / abs(epsilon) = Theta(1/abs(epsilon))
  $
  (and similarly $kappa_2(A) approx 4/abs(epsilon)$). Taking $epsilon = 10^(-12)$ and
  $hat(x) = (2, 0)^T$ yields $r = b - A hat(x) = (0, 10^(-12))^T$: the relative
  residual is $norm(r)_infinity / norm(b)_infinity approx 5 times 10^(-13)$, yet the
  relative forward error is $1$ (100% error), consistent with @na-prop-residual because
  $kappa_infinity (A) approx 4 times 10^12$.
] <na-ex-ill-conditioned>

== Stability is a property of the algorithm

Conditioning measures sensitivity of the exact mathematical map $F$. An algorithm $hat(F)$
running in floating-point arithmetic, by contrast, is judged by whether it produces the
exact answer to a *slightly perturbed problem*.

#definition("Backward error and backward stability")[
  Let $hat(F)$ be an algorithm computing approximations $hat(y) = hat(F)(d)$ to a problem
  $y = F(d)$ on an admissible input set $cal(D)$ under the standard model
  (@na-def-standard-model). Under a chosen norm and perturbation model with modest
  dimension-dependent factor $c(n)$, $hat(F)$ is *backward stable* (for sufficiently small
  $u$) if there exists a constant $C > 0$ independent of $d$ and $u$ such that for every
  nonzero admissible input $d$, $hat(F)(d)$ equals $F(d + delta d)$ for some small backward
  perturbation $delta d$:
  $
    exists C > 0, forall d in cal(D) without {0}, exists delta d, \
    (hat(F)(d) = F(d + delta d) and norm(delta d) <= C c(n) u norm(d)).
  $

  In particular, for a linear system $A x = b$ with nonzero $A$ and $b$, the *normwise
  backward error* of a computed vector $hat(x)$ is
  $
    eta(hat(x)) = inf { epsilon >= 0 : &exists delta A, delta b "with" (A + delta A) hat(x) = b + delta b, \
                                       &norm(delta A) <= epsilon norm(A), norm(delta b) <= epsilon norm(b) }.
  $
  Zero data require an absolute or mixed scaling. Replacing the simultaneous normwise
  bound $max(norm(delta A)/norm(A), norm(delta b)/norm(b)) <= epsilon$ by the sum
  $norm(delta A)/norm(A) + norm(delta b)/norm(b) <= epsilon$ alters the resulting normwise
  backward error by at most a factor of $2$ (since
  $max(a, b) <= a + b <= 2 max(a, b)$ for $a, b >= 0$). By contrast, the
  *componentwise relative backward error* requires entrywise bounds
  $abs((delta A)_(i j)) <= epsilon abs(A_(i j))$ and
  $abs((delta b)_i) <= epsilon abs(b_i)$, which enforce zero preservation
  ($(delta A)_(i j) = 0$ wherever $A_(i j) = 0$, and $(delta b)_i = 0$ wherever
  $b_i = 0$) and can exceed $eta(hat(x))$ by an arbitrarily large factor; the
  perturbation model must always be named alongside any bound.
] <na-def-backward>

Remarkably, for linear systems the infimum in @na-def-backward admits an explicit
closed-form formula in terms of the residual $r = b - A hat(x)$, due to Rigal and Gaches.

#proposition("Closed-form normwise linear backward error")[
  For nonzero $A in RR^(n times n)$, $b in RR^n$, and computed $hat(x) in RR^n$ satisfying
  $norm(A) norm(hat(x)) + norm(b) > 0$ (in particular whenever $b != 0$, as in
  @na-def-backward), with residual $r = b - A hat(x)$, the normwise backward error defined
  in @na-def-backward equals
  $
    eta(hat(x)) = norm(r) / (norm(A) norm(hat(x)) + norm(b)).
  $
] <na-prop-rigal-gaches>

*Proof strategy.* Obtain the lower bound directly from the triangle inequality on
$r = delta A hat(x) - delta b$. For attainability when $hat(x) != 0$, construct a rank-one
matrix perturbation $delta A$ proportional to $r w^T$ using a unit-dual-norm functional
$w^T$ satisfying $w^T hat(x) = norm(hat(x))$.

#proof[
  If $(A + delta A) hat(x) = b + delta b$ with $norm(delta A) <= epsilon norm(A)$ and
  $norm(delta b) <= epsilon norm(b)$, then $r = b - A hat(x) = delta A hat(x) - delta b$
  gives
  $
    norm(r) <= norm(delta A) norm(hat(x)) + norm(delta b) <= epsilon (norm(A) norm(hat(x)) + norm(b)),
  $
  so every admissible $epsilon$ satisfies
  $epsilon >= eta_0 := norm(r) / (norm(A) norm(hat(x)) + norm(b))$.

  Conversely, if $hat(x) = 0$ (so $norm(b) > 0$ and $r = b$), taking $delta A = 0$ and
  $delta b = -r$ achieves $epsilon = norm(r)/norm(b) = eta_0$. If $hat(x) != 0$, Part VI's norming corollary
(#part-ref(<co4-u4-cor-norming>, [Chapter 8])) supplies a vector $w in RR^n$ with
$w^T hat(x) = norm(hat(x))$ and $abs(w^T z) <= norm(z)$ for all $z in RR^n$ (explicitly,
$w = hat(x) slash norm(hat(x))_2$ in the 2-norm, and $w = op("sign")(hat(x)_j) e_j$ at an
index $j$ maximizing $abs(hat(x)_j)$ in the $infinity$-norm). Set
  $
    delta A = (norm(A) norm(hat(x))) / (norm(A) norm(hat(x)) + norm(b)) dot (r w^T) / norm(hat(x)), quad delta b = - norm(b) / (norm(A) norm(hat(x)) + norm(b)) r.
  $
  Then $delta A hat(x) - delta b = r = b - A hat(x)$, so $(A + delta A) hat(x) = b + delta b$.
  Moreover, for any $z$ with $norm(z) = 1$, $norm(r w^T z) = abs(w^T z) norm(r) <= norm(r)$,
  whence $norm(delta A) <= eta_0 norm(A)$ and $norm(delta b) = eta_0 norm(b)$.
]

Notice why @na-prop-rigal-gaches is so practical: instead of guessing a backward
perturbation, we compute the scaled residual $eta(hat(x))$ directly! At the same time,
this closed form applies strictly to the normwise model in @na-def-backward: for
$A = I_2$, $b = (1, delta)^T$, and $hat(x) = (1, 0)^T$ ($0 < delta << 1$),
@na-prop-rigal-gaches gives the 2-norm backward error
$eta(hat(x)) = delta / (1 + sqrt(1 + delta^2))$, whereas the componentwise relative model
must preserve $A_(21) = 0$ and therefore forces $(delta b)_2 = -delta$, giving
componentwise backward error $1$---arbitrarily larger than $eta(hat(x))$ as $delta -> 0^+$.
Returning to general differentiable problems $F$, combining backward stability with
@na-def-condition yields the
fundamental error equation of numerical analysis.

#theorem("Conditioning\u{2013}stability principle")[
  Suppose $F : U subset.eq RR^p -> RR^q$, with $U$ open, is Fr#("\u{00E9}")chet differentiable at a nonzero input
  $d$, with $F(d) != 0$, and an algorithm returns the exact perturbed output
  $F(d + delta d)$ with $norm(delta d) / norm(d) <= eta$. As $eta -> 0$, uniformly over
  such perturbations, the relative forward error satisfies
  $
    norm(F(d + delta d) - F(d)) / norm(F(d)) <= kappa_F (d) eta + o(eta),
  $
  where $kappa_F (d) = (norm(d)/norm(F(d))) norm(D F(d))$ is the local relative condition
  number.
] <na-thm-condition-stability>

*Proof strategy.* Expand $F(d + h) - F(d) = D F(d) h + r(h)$ using Fr#("\u{00E9}")chet
differentiability (#part-ref(<ra-u03-def-frechet>, [Part VI, Chapter 3])), define the
uniform little-$o$ modulus $omega(s)$, and divide by $norm(F(d))$.

#proof[
  Write $h = delta d$ with $norm(h) <= eta norm(d)$. Fr#("\u{00E9}")chet differentiability at $d$ gives
  $F(d + h) = F(d) + D F(d) h + r(h)$ where $norm(r(h)) slash norm(h) -> 0$ as $h -> 0$.
  Define $omega(s) = sup_(0 < norm(h) <= s) norm(r(h)) slash norm(h)$ for $s > 0$ (and
  $omega(0) = 0$); by definition $omega(s) -> 0$ as $s -> 0^+$. Applying the triangle
  inequality and $norm(D F(d) h) <= norm(D F(d)) norm(h)$ gives
  $
    norm(F(d + h) - F(d)) <= norm(D F(d)) eta norm(d) + omega(eta norm(d)) eta norm(d).
  $
  Dividing through by $norm(F(d)) != 0$ and factoring out
  $kappa_F (d) = (norm(d)/norm(F(d))) norm(D F(d))$ produces
  $
    norm(F(d + h) - F(d)) / norm(F(d)) &<= kappa_F (d) eta + (norm(d) / norm(F(d))) eta omega(eta norm(d)) \
                                       &= kappa_F (d) eta + o(eta).
  $
  Differentiability alone yields no $O(eta^2)$ remainder bound; that requires stronger
  second-order control such as a Lipschitz derivative.
]

In short, to first order, forward error is bounded by problem conditioning times backward
error. When an intermediate step artificially squares the conditioning of the problem,
even a backward-stable solver applied to that intermediate step becomes unstable for the
original problem.

#example("Normal equations square the conditioning")[
  Consider the $3 times 2$ L#("\u{00E4}")uchli matrix and right-hand side
  $
    A = mat(1, 1; epsilon, 0; 0, epsilon), quad b = mat(2; epsilon; epsilon),
  $
  for $0 < epsilon << 1$, whose exact least-squares solution $min_x norm(A x - b)_2$ is
  $x = (1, 1)^T$ with zero residual. Here $A^T A = mat(1 + epsilon^2, 1; 1, 1 + epsilon^2)$
  has eigenvalues $2 + epsilon^2$ and $epsilon^2$, so
  $kappa_2(A) = sqrt(2 + epsilon^2)/epsilon = Theta(1/epsilon)$, whereas forming $A^T A$
  squares the singular values and hence squares the condition number:
  $
    kappa_2(A^T A) = (2 + epsilon^2)/epsilon^2 = kappa_2(A)^2 = Theta(1/epsilon^2).
  $
  In binary64 ($u = 2^(-53) approx 1.11 times 10^(-16)$), once
  $epsilon < sqrt(u) approx 10^(-8)$, the entry $1 + epsilon^2$ rounds to $1$, so the
  computed normal matrix $op("fl")(A^T A) = mat(1, 1; 1, 1)$ becomes numerically singular
  before any linear solver even runs. By contrast, Householder QR (Chapter 6) acts
  orthogonally on $A$ without forming $A^T A$, avoiding condition-number squaring down to
  $epsilon approx u$.
] <na-ex-normal-equations>

#remark("Backward stability is not a synonym for zero error")[
  Backward stability bounds only the backward error ($O(c(n) u)$); it guarantees neither
  small forward error on ill-conditioned problems (where $kappa_F (d) u$ is large) nor low
  operation count (cost is independent of stability). Moreover, normwise and componentwise
  backward errors are not equivalent: on $op("diag")(1, 10^(-12)) x = (1, 10^(-12))^T$, an
  $O(u)$ normwise perturbation of $b$ can swamp the second coordinate by $O(10^12 u)$,
  whereas componentwise backward stability scales each perturbation by the corresponding
  entry.
]

#remark("Mixed forward-backward stability")[
  Some algorithms satisfy a slightly weaker guarantee called *mixed stability*: the
  computed $hat(y)$ lies within $O(u) norm(y)$ of $F(d + delta d)$ for a small backward
  perturbation $delta d$ ($norm(delta d) = O(u) norm(d)$). By @na-thm-condition-stability,
  the resulting first-order relative forward error is $O((1 + kappa_F (d)) u)$: one term
  is the direct output perturbation and the other comes from propagating the data perturbation.
]

Returning to the opening paradoxes, @na-prop-residual and @na-ex-ill-conditioned show why
a $10^(-14)$ residual cannot promise 14 digits when $kappa(A) = 10^(12)$, while
@na-thm-condition-stability and @na-ex-normal-equations show why an algorithm must avoid
artificially inflating the problem's conditioning.

#key-idea[
  Certifying a computed output separates three independent quantities: problem
  conditioning $kappa_F (d)$ in the chosen norm (@na-def-condition), algorithm backward
  error $eta$ in the stated perturbation model (@na-def-backward, @na-prop-rigal-gaches),
  and the first-order forward bound $kappa_F (d) eta$ (@na-thm-condition-stability), while
  arithmetic cost is evaluated independently.
]

#reference-note[
  The matrix norm definitions, Neumann perturbation analysis, Rigal--Gaches backward-error
  identity, and conditioning--stability framework follow Higham [H] and Trefethen and Bau
  [TB]; see `textbook/part13/SOURCES.md` for verified bibliographic metadata.
  Every proof in this chapter is complete using Part VI's Fr#("\u{00E9}")chet derivative
  (#part-ref(<ra-u03-sec-multivariable>, [Chapter 3])) and norming corollary
  (#part-ref(<co4-u4-cor-norming>, [Chapter 8])).
]

== Exercises

#exercise("2.1 * \u{2014} Residual bound")[
  Let $A=mat(1, 0; 0, 10^(-8))$ and $b=(1,10^(-8))^T$. A computed vector has residual $r=(0,10^(-12))^T$. Compute the relative residual in the 2-norm and give the upper bound from the proposition using $kappa_2(A)$. Why can the bound be pessimistic?
] <na-ex-2-1>

#exercise("2.2 \u{2014} Perturbation amplification")[
  For $A=mat(1, 1; 1, 1+epsilon)$, solve the exact system with $b=(2,2+epsilon)^T$. Show that $x=(1,1)^T$. Explain why a perturbation of size comparable to $epsilon$ in the second entry of $b$ can cause order-one error in the solution.
] <na-ex-2-2>

#exercise("2.3 \u{2014} Backward or forward?")[
  A program returns $hat(x)$ with residual norm $10^(-14)$, but the condition number is estimated as $10^12$. What can and cannot be concluded about 14-digit forward accuracy? State one additional diagnostic.
] <na-ex-2-3>

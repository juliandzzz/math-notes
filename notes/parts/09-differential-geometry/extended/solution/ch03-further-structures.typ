#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Extended Note C --- Further structures])

#solution(<dg-extC-exercise-symplectic>)[
  For a vector of the form
  $
    v = sum_i (a_i partial_(q^i) + b_i partial_(p_i)),
  $
  contraction gives
  $ i_v omega = sum_i (a_i dif p_i - b_i dif q^i). $
  If this is zero, linear independence of the
  coordinate one-forms forces every $a_i = b_i = 0$, proving nondegeneracy. In the
  wedge power only the $n!$ permutations that choose each pair once survive;
  because two-forms commute under the wedge product and $(dif q^i and dif p_i)^2 = 0$,
  all $n!$ terms match:
  $ omega^n / n! = dif q^1 and dif p_1 and ... and dif q^n and dif p_n. $
  Reordering from the paired sequence $(dif q^1, dif p_1, ..., dif q^n, dif p_n)$ to
  the Darboux block ordering $(dif q^1, ..., dif q^n, dif p_1, ..., dif p_n)$ of
  @dg-extC-thm-darboux moves each $dif q^k$ past $dif p_1, ..., dif p_(k-1)$, taking
  $1 + 2 + ... + (n - 1) = n(n - 1)/2$ adjacent transpositions; hence
  $
    omega^n / n! = (-1)^(n(n-1)/2) dif q^1 and ... and dif q^n and dif p_1 and ... and dif p_n
  $
  (already acquiring a minus sign when $n = 2$, since
  $dif q^1 and dif p_1 and dif q^2 and dif p_2 = -dif q^1 and dif q^2 and dif p_1 and dif p_2$).
  As *oriented volume forms*, $omega^n / n!$ therefore agrees with the paired
  coordinate form and differs from the $(q^1, ..., q^n, p_1, ..., p_n)$ form by
  the sign $(-1)^(n(n-1)/2)$; as an *unsigned volume measure* (density
  $|omega^n / n!|$), the sign drops out and the Liouville measure coincides with
  standard Lebesgue measure on $T^* RR^n$ in either coordinate ordering.
]
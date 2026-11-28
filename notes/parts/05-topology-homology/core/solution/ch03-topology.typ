#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 3 --- Topological Invariants and the Fundamental Group])

#solution(<co4-u1-exer-foundational>)[
  *(a)* Let $u : I -> I$ be continuous with $u (0) = 0$ and $u (1) = 1$, and set
  $H (s, t) = gamma ((1 - t) u (s) + t s)$. The second argument lies in the convex set $I$, so $H$ is continuous, and
  $H (s, 0) = (gamma compose u) (s)$, $H (s, 1) = gamma (s)$, while at $s = 0$ and $s = 1$ the value is $gamma (0)$ and $gamma (1)$ for
  every $t$: so $gamma compose u tilde.eq gamma " rel " partial I$. For $u (s) = op("min") (2 s, 1)$ one has $gamma compose u = gamma dot c$,
  and for $u (s) = op("max") (2 s - 1, 0)$ one has $gamma compose u = c dot gamma$; both unit laws follow.

  *(b)* Let $v$ be the piecewise-linear map of @co4-u1-thm-pi1-group. Comparing the intervals
  $[0, 1/4]$, $[1/4, 1/2]$, $[1/2, 1]$ with their images under $v$ shows $(gamma dot delta) dot epsilon = (gamma dot (delta dot epsilon)) compose v$,
  so (a) gives $[(gamma dot delta) dot epsilon] = [gamma dot (delta dot epsilon)]$.

  *(c)* The product of classes is well defined by @co4-u1-lem-concat-homotopy and associative by (b), and $[c]$ is a
  two-sided unit by (a). For the inverse, put $H (s, t) = gamma ((1 - t) 2 s)$ for $s <= 1/2$ and
  $H (s, t) = gamma ((1 - t) (2 - 2 s))$ for $s >= 1/2$: the branches agree at $s = 1/2$, $H (-, 0) = gamma dot overline(gamma)$ and
  $H (-, 1) = c_(x_0)$. So $[gamma] [overline(gamma)] = 1$, and $[overline(gamma)] [gamma] = 1$ after replacing $gamma$ by
  $overline(gamma)$. Hence $pi_1 (X, x_0)$ is a group.
]

#solution(<co4-u1-exer-contractible>)[
  *(a)* Let $i : A -> X$ be the inclusion of a retract, $r : X -> A$ with $r compose i = 1_A$, and let
  $H : 1_X tilde.eq c_p$. Then $K (a, t) = r (H (i (a), t))$ is a homotopy $A times I -> A$ with $K (a, 0) = r (i (a)) = a$ and
  $K (a, 1) = r (p)$, so $1_A tilde.eq c_(r (p))$ and $A$ is contractible.

  *(b)* $RR^2 without {0}$ deformation retracts onto $S^1$ (@co4-u1-ex-punctured-plane), so its fundamental group is
  $ZZ != 1$, whereas a contractible space has trivial fundamental group (@co4-u1-cor-contractible). For the disk,
  suppose $r : D^2 -> S^1$ had $r compose i = 1_(S^1)$. Then $r_* compose i_* = 1$ on $pi_1 (S^1, 1) tilde.equiv ZZ$, but $D^2$ is
  contractible, so $pi_1 (D^2, 1) = 1$ and $r_* compose i_*$ has trivial image. Contradiction.

  *(c)* Let $p_X$, $p_Y$ be the projections and
  $phi ([gamma]) = ([(p_X compose gamma)], [(p_Y compose gamma)])$. It is a homomorphism because both components are, and
  $psi (([alpha], [beta])) = [s mapsto (alpha (s), beta (s))]$ is inverse to it: the two composites are the identity on classes, since
  a homotopy of one coordinate extends constantly in the other. So
  $ pi_1 (X times Y, (x_0, y_0)) tilde.equiv pi_1 (X, x_0) times pi_1 (Y, y_0). $
]

#solution(<co4-u1-exer-lifting>)[
  If the lift $tilde(gamma)$ of a loop $gamma$ at $x_0$ from $tilde(x)_0$ is a loop, then
  $[gamma] = [p compose tilde(gamma)] = p_* ([tilde(gamma)])$ lies in $p_* (pi_1 (tilde(X), tilde(x)_0))$. Conversely let
  $[gamma] = p_* ([delta])$ with $delta$ a loop at $tilde(x)_0$, so $p compose delta tilde.eq gamma " rel " partial I$ by a homotopy $F$. Lift $F$
  to $tilde(F)$ with $tilde(F) (-, 0) = delta$. Each side path $t mapsto tilde(F) (j, t)$ with $j in {0, 1}$
  lies in the discrete fiber $p^(-1) (x_0)$, so it is constant at $delta (j) = tilde(x)_0$. Thus $tilde(F) (-, 1)$
  is the lift of $gamma$ starting at $tilde(x)_0$, and its endpoint is also $tilde(x)_0$.

  For $p_n (z) = z^n$ with $n >= 2$: if $eta$ is a loop at $1$ with lift $tilde(eta)$ from $0$, then
  $s mapsto n tilde(eta) (s)$ is a lift of $p_n compose eta$ from $0$, so $w (p_n compose eta) = n w (eta)$ and
  $(p_n)_* (pi_1 (S^1, 1)) = n ZZ$. A universal cover has simply connected total space, so the image of $(p_n)_*$ would
  have to be trivial; it is not, so $p_n$ is not the universal cover of $S^1$.
]

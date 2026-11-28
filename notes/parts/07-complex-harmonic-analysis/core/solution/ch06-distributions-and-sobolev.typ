#import "/notes/common/template.typ": solution

== Chapter 6 #("\u{00B7}") Distributions and Sobolev spaces

#solution(<cha-ex-delta-derivative>)[The derivative rule gives
$ cal(F)(delta'_0)(xi)=2 pi i xi hat(delta_0)(xi)=2 pi i xi . $
]

#solution(<cha-ex-delta-sobolev>)[By @cha-c06-thm-dist-rules and @cha-c06-ex-delta-ft ($hat(delta_0) = 1$), $cal(F)(partial_j delta_0)(xi) = 2 pi i xi_j$, so $partial_j delta_0 in H^s (RR^n)$ if and only if
$ 4 pi^2 integral_(RR^n) (1 + 4 pi^2 |xi|^2)^s xi_j^2 dif xi < infinity. $
Since $4 pi^2 xi_j^2 <= 1 + 4 pi^2 |xi|^2$, the integrand is at most $(1 + 4 pi^2 |xi|^2)^(s + 1)$, which is integrable by @cha-c06-ex-delta-hs whenever $s + 1 < -n / 2$, i.e., $s < -n / 2 - 1$.

For $s >= -n / 2 - 1$, nonnegativity of the integrand allows us to bound the integral from below over any cone $Gamma_c = {xi in RR^n : |xi_j| >= c |xi|}$ ($0 < c <= (n + 3)^(-1/2)$). Restricting to $Gamma_c$ avoids the hyperplane $xi_j = 0$ where the factor $xi_j^2$ vanishes while ensuring $xi_j^2 >= c^2 |xi|^2$ on $Gamma_c$: on the dyadic boxes
$ Q_k = {xi in RR^n : 2^k <= xi_j < 2^(k + 1), 0 <= xi_l < 2^k "for" l != j} subset Gamma_c quad (k >= 0), $
one has $|Q_k| = 2^(n k)$, $2^k <= |xi| < 2^k sqrt(n + 3)$, and $xi_j^2 >= 2^(2 k)$, so the integrand is bounded below by $c'_(s, n) 2^(2(s + 1) k)$. Summing $2^((2(s + 1) + n) k)$ over $k >= 0$ diverges whenever $2 s + n + 2 >= 0$, i.e., $s >= -n / 2 - 1$. Thus $partial_j delta_0 in H^s (RR^n)$ precisely for $s < -n / 2 - 1$.]

#solution(<cha-ex-multiplier>)[The bound $|m(xi)|<=C(1+|xi|)^2$ is bounded by a constant multiple of $(1+4 pi^2|xi|^2)$, the weight for two derivatives. Therefore $T_m:H^s->H^(s-2)$ is bounded.]
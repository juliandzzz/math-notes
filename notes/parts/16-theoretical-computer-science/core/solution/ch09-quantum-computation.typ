#import "/notes/common/template.typ": solution

== Quantum Computation

#solution(<tcs-u9-exer-bell>)[
  Expanding $(alpha |0 chevron.r + beta |1 chevron.r) times.o (gamma |0 chevron.r + delta |1 chevron.r)$ gives $alpha gamma |00 chevron.r + alpha delta |01 chevron.r + beta gamma |10 chevron.r + beta delta |11 chevron.r$. Matching coefficients with $(|00 chevron.r + |11 chevron.r) / sqrt(2)$ requires $alpha gamma = beta delta = 1 / sqrt(2)$ (so $alpha, beta, gamma, delta$ are all nonzero), contradicting $alpha delta = 0$.
]

#solution(<tcs-u9-exer-qft-unitary>)[
  The $(x, x')$-entry of $"QFT"_Q^dagger "QFT"_Q$ is
  $
    chevron.l x | "QFT"_Q^dagger "QFT"_Q | x' chevron.r = frac(1, Q) sum_(y = 0)^(Q - 1) omega^((x' - x) y).
  $
  If $x = x'$, every term is $1$, giving $Q / Q = 1$. If $x != x'$, then $omega^(x' - x) != 1$ while $(omega^(x' - x))^Q = 1$, so the geometric series sums to $(1 - omega^(Q(x' - x))) / (1 - omega^(x' - x)) = 0$. Hence $"QFT"_Q^dagger "QFT"_Q = I_Q$.
]

#solution(<tcs-u9-exer-grover-multi>)[
  Let $|w chevron.r := M^(-1 / 2) sum_(x : f(x) = 1) |x chevron.r$ and $|u chevron.r := (N - M)^(-1 / 2) sum_(x : f(x) = 0) |x chevron.r$. Then $|s chevron.r = sin(theta) |w chevron.r + cos(theta) |u chevron.r$ with $sin(theta) = sqrt(M / N)$. The reflections $O_f$ and $D$ preserve $"span"{|u chevron.r, |w chevron.r}$, and their composition $D O_f$ rotates that plane by $2 theta$ toward $|w chevron.r$. Setting $k = floor((pi / 4) / theta) = O(sqrt(N / M))$ rotates $|s chevron.r$ to within angle $theta$ of $|w chevron.r$, achieving measurement probability $sin^2((2 k + 1) theta) >= 1 - M / N$.
]

#import "/notes/common/template.typ": solution

== Randomized Computation and Derandomization

#solution(<tcs-u5-exer-zpp>)[
  *($=>$)* Suppose $L in "RP" inter "coRP"$ via one-sided machines $M_1$ (no false positives, accepts $x in L$ with prob $>= 1 / 2$) and $M_0$ (no false negatives, rejects $x in.not L$ with prob $>= 1 / 2$). Run $M_1(x)$ and $M_0(x)$ repeatedly on fresh randomness: if $M_1$ outputs $1$, halt and output $1$; if $M_0$ outputs $0$, halt and output $0$; otherwise repeat. The output is always exact, and each iteration halts with probability $>= 1 / 2$, so the expected number of iterations is at most $2$, giving expected polynomial time.

  *($<=$)* Suppose $M$ never errs and has expected running time $<= p(n)$. To put $L in "RP"$, simulate $M(x)$ for at most $2 p(n)$ steps; if $M$ halts, output its answer, else output $0$. By Markov's inequality, $M$ fails to halt with probability $<= p(n) / (2 p(n)) = 1 / 2$. Hence for $x in.not L$ we always output $0$, and for $x in L$ we output $1$ with probability $>= 1 / 2$. Outputting $1$ on timeout symmetrically places $L in "coRP"$.
]

#solution(<tcs-u5-exer-sz-field>)[
  Take $P(x_1) = x_1^2 + x_1 in FF_2[x_1]$. It is a nonzero polynomial of degree $d = 2$, yet $0^2 + 0 = 0$ and $1^2 + 1 = 0$ in $FF_2$, so $P$ vanishes identically on $FF_2^n$. This does not contradict @tcs-u5-lem-schwartz-zippel because $|S| = |FF_2| = 2$, so the upper bound is $d / |S| = 2 / 2 = 1$, which vacuously allows probability $1$. To make @tcs-u5-lem-schwartz-zippel nontrivial over $FF_2$, one evaluates over a finite extension field $FF_(2^k)$ with $2^k > d$.
]

#solution(<tcs-u5-exer-pairwise-maxcut>)[
  If $V(G)$ is empty, use the empty cut. Otherwise let $n = |V(G)|$ and $k = ceil(log_2(n + 1))$. Index vertices by distinct nonzero vectors $v in FF_2^k without {0}$. Draw a uniform vector $a <--_R FF_2^k$ and color vertex $v$ by $c(v) := chevron.l a, v chevron.r mod 2$. For any two distinct vertices $u != v$, $u$ and $v$ are linearly independent over $FF_2$, so $(c(u), c(v))$ is uniform on ${0, 1}^2$, hence $"Pr"[c(u) != c(v)] = 1 / 2$. By linearity of expectation, $EE["cut"(c)] = |E(G)| / 2$. Since there are only $2^k <= 2 n$ choices of $a in FF_2^k$, enumerating all $2^k$ choices deterministically in polynomial time is guaranteed to find a cut of size at least $|E(G)| / 2$.
]

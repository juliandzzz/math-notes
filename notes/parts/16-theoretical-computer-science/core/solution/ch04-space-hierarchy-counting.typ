#import "/notes/common/template.typ": solution

== Space Complexity, the Polynomial Hierarchy, and Counting

#solution(<tcs-u4-exer-logspace-comp>)[
  Let $M_f$ and $M_g$ be logspace transducers for $f$ and $g$, with one-way write-only output tapes. Since a halting $M_f$ cannot repeat a configuration of its control, input head and work tapes (the output has no influence on later transitions), it halts in $2^(O(log n)) = "poly"(n)$ steps. Thus the output length and any index in $f(x)$ fit in $O(log |x|)$ bits. Simulate $M_g$ while tracking its virtual input-head position on $f(x)$. First count $|f(x)|$ by running $M_f(x)$ once, to recognize both endmarkers. Whenever $M_g$ reads an interior position $i$, rerun $M_f(x)$ and count its emitted symbols up to symbol $i$, then resume $M_g$ with that symbol. Both work tapes and the counters together use $O(log |x|)$ space.
]

#solution(<tcs-u4-exer-2sat-nl>)[
  Accept malformed encodings and formulas containing an empty clause immediately for $overline("2SAT")$. Treat unit clauses as doubled literals. By @tcs-u3-exer-2sat, the remaining formula is unsatisfiable iff some variable $x$ has directed paths $x ~> not x$ and $not x ~> x$ in the implication graph $G_phi$. A logspace nondeterministic machine guesses $x$ and verifies each reachability claim in turn, generating edges by rescanning the formula. Thus $overline("2SAT") in "NL"$, and @tcs-u4-thm-immerman-szelepcsenyi gives $"2SAT" in "NL"$.

  For $"NL"$-hardness, reduce $overline("PATH") <=_L "2SAT"$ (sufficient since $"NL" = "coNL"$). Map malformed encodings to a fixed satisfiable formula. Given $(G, s, t)$, create a variable $x_v$ for each vertex $v$, add clauses $(not x_u or x_v)$ for each edge $(u, v)$, and add unit clauses $(x_s)$ and $(not x_t)$. These clauses can be streamed in logspace. If $t$ is reachable from $s$, the edge clauses force $x_t = 1$ from $x_s = 1$, contradicting $(not x_t)$. Otherwise set $x_v = 1$ exactly for the vertices reachable from $s$.
]

#solution(<tcs-u4-exer-ph-pspace>)[
  If $"PH" = "PSPACE"$, then $"TQBF" in "PH" = union.big_(k >= 0) Sigma_k^p$, so $"TQBF" in Sigma_k^p$ for some finite integer $k$. Because $"TQBF"$ is $"PSPACE"$-complete under polynomial-time reductions (@tcs-u4-thm-tqbf) and $Sigma_k^p$ is closed downward under polynomial-time reductions, every language in $"PSPACE"$ (and hence in $"PH"$) belongs to $Sigma_k^p$.
]

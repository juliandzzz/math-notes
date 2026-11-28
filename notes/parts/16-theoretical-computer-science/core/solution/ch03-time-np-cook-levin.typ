#import "/notes/common/template.typ": solution

== Time Complexity, P, NP, and Cook--Levin

#solution(<tcs-u3-exer-np-conp>)[
  Assume $L$ is $"NP"$-complete and $L in "coNP"$. Take any $A in "NP"$. Since $L$ is $"NP"$-hard, $A <=_p L$ via a polynomial-time map $f$, meaning $x in A <=> f(x) in L$, hence $x in overline(A) <=> f(x) in overline(L)$. Because $L in "coNP"$, we have $overline(L) in "NP"$, and composing the $"NP"$ verifier for $overline(L)$ with $f$ yields an $"NP"$ verifier for $overline(A)$, so $A in "coNP"$. Thus $"NP" subset.eq "coNP"$, and taking complements gives $"coNP" subset.eq "NP"$.
]

#solution(<tcs-u3-exer-2sat>)[
  Reject an empty clause and replace each unit clause $(u)$ by $(u or u)$. Then build the directed implication graph $G_phi$ on the $2 n$ literals with edges $not u -> v$ and $not v -> u$ for every clause $(u or v)$. Note that $G_phi$ is skew-symmetric: $a -> b$ iff $not b -> not a$. If $x$ and $not x$ lie in the same strongly connected component (SCC), there are directed paths $x ~> not x$ and $not x ~> x$; any truth assignment satisfying every implication forces $x => not x$ and $not x => x$, which is impossible.

  Conversely, assume no $x$ shares an SCC with $not x$. Give each SCC its index in a topological order of the condensation DAG. Set a literal $ell$ to $1$ iff its SCC has a larger index than the SCC of $not ell$. This assigns opposite values to each pair of complementary literals. If an edge $a -> b$ went from a true literal to a false one, the edge and its contrapositive would give $"index"(a) <= "index"(b) < "index"(not b) <= "index"(not a) < "index"(a)$, a contradiction. Thus all implications and clauses are satisfied, and the SCCs and their order take linear time to compute.
]

#solution(<tcs-u3-exer-padding>)[
  Let $L in "NEXP"$ be decided by a nondeterministic Turing machine $N$ in time $2^(n^c)$. Define the padded language
  $
    L_("pad") := { x "#" 1^(2^(|x|^c)) | x in L }.
  $
  Encode the delimiter using a fixed-length binary code. On a candidate padded input, count the suffix length, check that it consists of ones, and check that this length is a power of two with binary exponent $|x|^c$; this format check is polynomial in the actual input length, even on malformed inputs. On a well-formed input of length $m$, the nondeterministic run of $N$ on $x$ takes time at most $2^(|x|^c) <= m$, putting $L_("pad") in "NP"$. If $"P" = "NP"$, a deterministic decider runs in time $O(m^k)$ for some $k$. Generating the padded input and applying that decider takes $2^(O(|x|^c))$ time, so $L in "EXP"$.
]

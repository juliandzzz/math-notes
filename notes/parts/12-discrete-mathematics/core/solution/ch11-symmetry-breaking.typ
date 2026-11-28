#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 11 --- Symmetry Breaking])

#solution(<dm-sb-exer-mis>)[
  On the path $v_1-v_2-v_3-v_4$, the candidate set $\{v_1,v_3\}$ contains no adjacent pair, so both are accepted. Deactivating them and their neighbors removes all four vertices, and the output $\{v_1,v_3\}$ is an MIS.

  If only $v_2$ is a candidate, it is accepted and deactivates $v_1,v_2,v_3$. The remaining vertex $v_4$ is isolated, so it is accepted in the next iteration; the final MIS is $\{v_2,v_4\}$. If the candidates are $v_1$ and $v_4$, both are accepted, since they are not adjacent, and their closed neighborhoods again cover the path; the MIS is $\{v_1,v_4\}$. By contrast, if $v_2$ and $v_3$ both become candidates in the first iteration, each has degree $2$, so they block each other and neither is accepted in that iteration.

  Each listed output is independent, and every vertex not selected is adjacent to a selected vertex, which proves maximality. Maximality means no vertex can be added; maximum cardinality means no independent set is larger. These notions differ in general: in the star $K_(1,3)$, its center alone is a maximal independent set of size $1$, while the three leaves form a maximum independent set of size $3$.

  For $n>=2$, Luby's theorem gives expected $O(log n)$ rounds and, for each fixed $c>0$, at most $C_c log n$ rounds with probability at least $1-n^(-c)$. The isolated single vertex terminates in one iteration. These are separate runtime guarantees; whenever the algorithm terminates, its output is correct by @dm-sb-lem-luby-correct.
]

#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 9 --- Advanced Treewidth and Graph Decompositions])

#solution(<dm-tw-exer-elimination>)[
  For a first run, choose the ordering $v_1,v_3,v_2,v_4$. Eliminating
  $v_1$ has later neighbors $\{v_2,v_4\}$, so add the fill edge $v_2v_4$.
  In the filled graph, the later-neighbor sets for $v_3,v_2,v_4$ are
  respectively $\{v_2,v_4\}$, $\{v_4\}$, and $emptyset$. Their sizes are
  $2,1,0$, so this ordering has width $2$.

  For the specified ordering $v_1,v_2,v_3,v_4$, eliminating $v_1$ again
  adds $v_2v_4$. The later-neighbor sets are then
  $\{v_2,v_4\}$, $\{v_3,v_4\}$, $\{v_4\}$, and $emptyset$, of sizes
  $2,2,1,0$. Its width is also $2$: the first elimination already creates
  a triangle on the remaining vertices, and subsequent eliminations cannot
  increase the maximum number of later neighbors beyond two.
]
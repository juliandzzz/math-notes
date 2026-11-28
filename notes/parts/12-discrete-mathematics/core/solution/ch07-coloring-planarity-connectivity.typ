#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 7 --- Coloring, Planarity, and Connectivity])

#solution(<dm-cp-exer-obstructions>)[
  The graph $K_5$ has $n=5$ vertices and $m=10$ edges, but a simple planar
  graph on five vertices has at most $3n-6=9$ edges. Thus $K_5$ is
  nonplanar. The graph $K_(3,3)$ is simple and bipartite, with $n=6$ and
  $m=9$; a simple bipartite planar graph on six vertices has at most
  $2n-4=8$ edges, so $K_(3,3)$ is also nonplanar. These calculations
  establish two specific obstructions. They do not show that every nonplanar
  graph contains a subdivision of one of them; that structural converse is
  Kuratowski's theorem, which requires a separate argument.
]
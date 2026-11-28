#import "/notes/common/template.typ": appendix-section, solution
#import "/notes/common/references.typ": note-ref, part-ref

#appendix-section([Chapter 2 --- Graph Theory])

#solution(<dm-g-exer-hom>)[
  *(a)* The edges of $G$ are $01$ and $12$, and both are edges of $H=K_3$.
  Thus the identity map preserves adjacency and is a bijection. It does not
  reflect adjacency: $0$ and $2$ are adjacent in $H$ but not in $G$. Its inverse
  therefore is not a homomorphism, so the map is not an isomorphism.

  *(b)* By definition, an isomorphism is a bijective homomorphism whose inverse
  also preserves adjacency. If $f$ reflects adjacency, then for an edge $x y$ of
  $H$, write $x=f(u)$ and $y=f(v)$ using surjectivity. Reflection gives
  $u ~_G v$, so $f^(-1)(x) ~_G f^(-1)(y)$; hence the inverse is a homomorphism.
  Conversely, if $f$ is an isomorphism, apply its inverse homomorphism to any
  edge $f(u) ~_H f(v)$ to obtain $u ~_G v$.
]

#solution(<dm-g-exer-calc>)[
  The edges $12,23,34,41$ form a 4-cycle on ${1,2,3,4}$, and $35,56,63$ form
  a triangle on ${3,5,6}$. The edge $78$ is a separate component. Thus the
  components are ${1,2,3,4,5,6}$ and ${7,8}$. The degrees are
  $d(1)=2$, $d(2)=2$, $d(3)=4$, $d(4)=2$, $d(5)=2$, $d(6)=2$, and
  $d(7)=d(8)=1$; their sum $16$ is twice the eight edges.

  A spanning forest consists of $12,23,34,35,56$ in the first component and
  $78$ in the second; it has $6+2-2=6$ edges. The graph is not bipartite,
  because $3-5-6-3$ is a cycle of length $3$. Along an odd cycle a two-part
  coloring would have to alternate and return to its starting vertex in the
  opposite part, a contradiction.
]

#solution(<dm-g-exer-forest>)[
  Each component of a finite forest is a finite tree. If its $i$th component has
  $n_i$ vertices, the tree edge-count theorem gives $n_i-1$ edges. Summing over
  the $c$ components yields
  $ |E(F)| = sum_(i=1)^c (n_i-1) = (sum_i n_i)-c = n-c. $
  For a tree $c=1$, so $|E|=n-1$. The finiteness is used both to list the
  components and to apply the finite tree edge-count induction to each one;
  it is not legitimate to subtract cardinalities in this way for infinite
  graphs. For instance, the bi-infinite path is an infinite tree with no leaf.
]

#solution(<dm-g-exer-closure>)[
  Write $A(u,v)$ for adjacency. A walk of length zero gives reflexivity of
  reachability, and concatenation gives transitivity. Every adjacency is a
  walk of length one, so reachability is a reflexive--transitive relation
  containing $A$. Conversely, any reflexive--transitive relation containing
  $A$ contains the endpoints of every finite walk, by induction on its length.
  Therefore reachability is the least reflexive--transitive relation containing
  adjacency: it is that relation's reflexive--transitive closure.

  Reversing undirected walks makes reachability symmetric, so it is an
  equivalence relation. Its classes are exactly the components by definition;
  the quotient set $V slash R_G$ is thus the set of components. In #note-ref(<extF-order-theory>, [Part II Extended Note: Order Theory and Thin Categories]), passing from a preorder to the poset of equivalence classes is the
  quotient by the equivalence $x <= y$ and $y <= x$. Here reachability is
  already symmetric, so its equivalence classes are the components themselves.
]
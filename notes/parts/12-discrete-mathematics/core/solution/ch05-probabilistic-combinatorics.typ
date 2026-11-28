#import "/notes/common/template.typ": appendix-section

#let dm-text-solution(target, title, body) = block(
  width: 100%,
  inset: (left: 1em),
  above: 0.8em,
  below: 0.9em,
)[
  #set text(size: 10.5pt)
  #strong[Solution to #link(target)[#title].] #body
]

#appendix-section([Chapter 5 --- Probabilistic Combinatorics])

#dm-text-solution(<dm-p-exer-ordering>, [Use a random ordering])[
  For an edge $u v$, if both endpoints were selected, then $u$ would have to
  precede $v$ and $v$ would have to precede $u$ in the ordering, which is
  impossible. Thus the selected vertices form an independent set. A fixed
  vertex $v$ is first among itself and its neighbors with probability
  $1/(d(v)+1)$. In a path on $n>=2$ vertices, the two endpoints have degree
  $1$ and the other $n-2$ vertices have degree $2$, so linearity of expectation
  gives
  $ E|S|=2 dot 1/2+(n-2) dot 1/3=(n+1)/3. $
  Some ordering therefore selects at least this many vertices. For $n=2$ this
  expectation is $1$, equal to $n/(Delta+1)$ with $Delta=1$. For $n>=3$,
  $Delta=2$ and $(n+1)/3=n/(Delta+1)+1/3$, a stronger expected-size lower
  bound than the general $n/(Delta+1)$ estimate.
]

#dm-text-solution(<dm-p-exer-hypergraph>, [Hypergraph coloring])[
  Color every vertex independently red or blue, giving the finite probability
  space of all $2^|V|$ colorings. For each hyperedge $e$, let $A_e$ be the
  event that $e$ is monochromatic; then
  $ P(A_e)=2 dot 2^(-|e|)<=2^(-3)=1/8. $
  Join two such events when their hyperedges intersect. This dependency graph
  has maximum degree at most $D=1$. An event $A_e$ depends only on the colors
  in $e$, while the whole joint family of its non-neighbor events depends
  only on colors outside $e$; independent vertex colors therefore give the
  required joint-independence condition. The symmetric Local Lemma applies
  because
  $ 1/8 <= 1/(2 e)=1/(e(D+1)) $
  (indeed $e<4$). With positive probability no hyperedge is monochromatic,
  so such a two-coloring exists.
]
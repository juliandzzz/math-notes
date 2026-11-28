#heading(level: 2, numbering: none, outlined: false)[Order theory, fixed points, and entailment]

The shared comparisons $x <= y$ and $x < y$ remain in the Core notation table;
the following symbols are used in Extended Note 6.

#set text(size: 9.5pt)
#table(
  columns: (1fr, 2.6fr),
  inset: 5pt,
  align: (left, left),
  table.header([*Symbol*], [*Meaning*]),
  [$x R y$], [$R$ is a binary relation and $(x,y)$ belongs to it],
  [$x prec.curly.eq y$], [preorder comparison],
  [$x tilde.op y$], [mutual comparison in a preorder; used for its posetal quotient],
  [$x parallel y$], [incomparable elements of a poset],
  [$x prec y$], [$y$ covers $x$ in a finite poset],
  [$P^op$], [the dual poset, with every comparison reversed],
  [$P / tilde.op$], [the poset obtained by identifying elements related in both directions],
  [$x inter.sq y$, $x union.sq y$], [meet and join of two elements],
  [$inter.sq S$, $union.sq S$], [infimum and supremum of a subset, when they exist],
  [$bot$, $top$], [least and greatest elements of a bounded poset],
  [$x'$, $x => y$, $not x$], [Boolean complement, Heyting implication, and pseudocomplement],
  [$"Fix"(f)$, $"Pre"(f)$, $"Post"(f)$], [fixed, pre-fixed and post-fixed points of $f$],
  [$mu f$, $nu f$], [least and greatest fixed points of a monotone map],
  [$omega$], [the first infinite ordinal; also the limit stage of an increasing Kleene chain],
  [$NN$, $infinity$], [natural numbers, with $infinity$ adjoined as a greatest element in the iteration exercise],
  [$phi tack.r psi$], [syntactic provability, a preorder on formulas],
  [$phi models psi$], [semantic entailment],
  [$phi eq.triple psi$], [logical equivalence, mutual provability],
)

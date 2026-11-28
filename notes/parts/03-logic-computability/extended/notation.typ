#import "/notes/common/template.typ": part-opening

#heading(level: 2, numbering: none, outlined: false)[Types and derivations]

The symbols below supplement the notation of the Core chapters. They occur mainly in
the notes on proof systems and type theory, where the dependent product and sum are
the objects of study; in the Core chapters the same data are written with ordinary
function and pair notation.

#set text(size: 10pt)

#table(
  columns: (1.05fr, 3fr),
  inset: 5pt,
  align: (left, left),
  table.header([*Symbol*], [*Meaning*]),
  [$Gamma tack.r phi$], [$phi$ is derivable from the assumptions $Gamma$],
  [$Gamma tack.r_D phi$], [derivability in the derivation system $D$],
  [$t : alpha$], [the term $t$ has type $alpha$],
  [$alpha -> beta$], [the type of functions from $alpha$ to $beta$],
  [$Pi x : alpha, beta$], [dependent function type],
  [$Sigma x : alpha, beta$], [dependent pair type],
  [$"Type"_u$], [a universe of types],
  [#raw("Prop")], [the type of propositions in Lean],
  [$lambda x : alpha, t$], [a function term],
  [$t[s/x]$], [capture-avoiding substitution],
  [$beta$-, $eta$-reduction], [the computation rules of the lambda calculus],
  [$B^A$, $op("ev")$, $op("curry")$], [exponential object, evaluation morphism, and currying bijection in a Cartesian closed category],
)

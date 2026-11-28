#import "/notes/common/template.typ": part-opening

#part-opening([Notation]) <p3-sec-notation>

#set text(size: 10pt)
#table(
  columns: (1.05fr, 3fr),
  inset: 5pt,
  align: (left, left),
  table.header([*Symbol*], [*Meaning*]),
  [$phi, psi, chi$], [formulas; $Gamma, Delta$ are sets of formulas],
  [$t, s$], [terms; $x, y, z$ are variables],
  [$L, Sigma$], [a language or signature; $F$ function symbols, $P$ predicate symbols],
  [$M, NN$], [a structure (model); $|M|$ is its domain],
  [$M models phi$], [the sentence $phi$ is true in $M$],
  [$T models phi$], [every model of $T$ satisfies $phi$ (semantic consequence)],
  [$models phi$], [$phi$ is valid: true in every structure],
  [$T tack.r phi$], [$phi$ is derivable from $T$ in the proof system under discussion],
  [$tack.r phi$], [$phi$ is a theorem of the proof system],
  [$Gamma tack.r phi$], [a sequent: from the assumptions $Gamma$ derive $phi$],
  [$phi [t/x]$], [substitution of term $t$ for variable $x$, capture-avoiding],
  [$NN, ZZ, QQ, RR$], [natural numbers, integers, rationals, reals],
  [$P -> Q$], [implication; $P and Q$, $P or Q$, $not P$ are as usual],
  [$forall x, phi$], [universal quantification; $exists x, phi$ is existential],
  [$lambda x, t$], [lambda abstraction; $t[s/x]$ is substitution],
  [$alpha -> beta$, $alpha times beta$], [function and product types],
  [#raw("Nat"), #raw("Prop"), #raw("Type")], [Lean's type of natural numbers, propositions, and universes],
)

#heading(level: 2, numbering: none, outlined: false)[Conventions]

- "iff" abbreviates "if and only if"; $P <-> Q$ abbreviates $(P -> Q) and (Q -> P)$.
- A *theory* is a set of sentences closed under semantic consequence, or the set
  of axioms generating it; the context makes clear which is meant.
- "Effective" means computable by a Turing machine, equivalently by a
  general-recursive procedure (or partial-recursive for partial functions);
  the primitive-recursive functions form a strict subclass.
- Lean code is displayed in a monospaced face. Names such as #raw("Nat.rec") refer to
  actual declarations in the project or in mathlib.
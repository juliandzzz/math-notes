#import "/notes/common/template.typ": part-opening
#import "/notes/common/tables.typ": data-table

#part-opening([Notation]) <p1-sec-notation>

The table collects the symbols used across the eight chapters. Each entry is
introduced where it is first needed; this page is a reference, not a definition.

#set text(size: 9.5pt)
#data-table(
  (
    ([$a in A$, $A subset.eq B$], [membership and inclusion]),
    ([$A union B$, $A inter B$, $A without B$, $A^c$], [union, intersection, difference, complement in a fixed universe]),
    ([$cal(P)(A)$], [the power set of $A$]),
    ([$(a,b)$, $A times B$], [ordered pair and Cartesian product]),
    ([$union.big_(i in I) A_i$, $inter.big_(i in I) A_i$], [union and intersection of an indexed family]),
    ([$R subset.eq A times B$, $a R b$], [a binary relation and its infix notation]),
    ([$R^(-1)$, $R compose S$], [converse and composition of relations]),
    ([$[a]_approx$, $A / approx$], [equivalence class and quotient set]),
    ([$x <= y$, $x < y$], [preorder, partial order and strict order]),
    ([$f : A -> B$, $f(a)$], [a function, its domain $A$ and codomain $B$]),
    ([$f(S)$, $f^(-1)(T)$], [image of a subset and preimage of a subset]),
    ([$B^A$, $iota_A$], [the set of functions $A -> B$, and the identity function on $A$]),
    ([$g compose f$], [composition: first $f$, then $g$]),
    ([$dot$, $e$, $a^(-1)$], [a binary operation, its identity, and an inverse]),
    ([$op("Semigroup")$, $op("Monoid")$, $op("Grp")$], [the categories of semigroups, monoids and groups]),
    ([$L = (F, R, a)$], [a signature: function symbols, relation symbols, arity]),
    ([$|M|$, $f^M$, $R^M$], [the carrier of an $L$-structure and the interpretations of its symbols]),
    ([$M models phi$], [the sentence $phi$ is true in the structure $M$]),
    ([$A : "Type"$, $a : A$], [type annotation: $A$ is a type and $a$ has type $A$]),
    ([$"Prop"$], [the type of propositions, in the type-theoretic reading]),
  ),
  columns: (1.15fr, 3fr),
  header: ([Symbol], [Meaning]),
)

#heading(level: 2, numbering: none, outlined: false)[Conventions]

- Composition is written in diagrammatic order: $g compose f$ means first $f$,
  then $g$. This is the convention used in Parts II and III as well.
- A function is a relation, not a primitive object: $f subset.eq A times B$ is
  functional when every $a in A$ has exactly one value. The notation $f : A -> B$
  records domain and codomain, and the codomain need not equal the image.
- A partial order is a preorder with antisymmetry; a total order is a partial
  order in which every two elements are comparable.
- A group is a monoid in which every element is invertible. The identity and the
  inverse are unique, and both facts are proved rather than assumed.
- A signature is vocabulary, a structure interprets it, and a theory selects the
  structures that satisfy its axioms. The three notions are kept separate.

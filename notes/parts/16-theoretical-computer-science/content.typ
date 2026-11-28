// Theoretical Computer Science composition for Part XVI and its standalone
// course entry point.

#import "/notes/common/template.typ": division, part-banner, solutions-chapter

#let part-info = (number: "XVI", title: "Theoretical Computer Science")

#let frontmatter() = {
  include "/notes/parts/16-theoretical-computer-science/frontmatter/motivation.typ"
  include "/notes/parts/16-theoretical-computer-science/frontmatter/reading-map.typ"
  include "/notes/parts/16-theoretical-computer-science/frontmatter/notation.typ"
}

#let core() = {
  counter(heading).update(0)
  counter(heading.where(level: 1)).update(0)

  show figure.where(kind: "theorem"): set block(breakable: false)
  show figure.where(kind: "definition"): set block(breakable: false)
  show figure.where(kind: "example"): set block(breakable: false)
  show figure.where(kind: "exercise"): set block(breakable: false)
  show heading: it => {
    set text(hyphenate: false)
    it
  }

  include "/notes/parts/16-theoretical-computer-science/core/ch01-automata-formal-languages.typ"
  include "/notes/parts/16-theoretical-computer-science/core/ch02-boolean-circuits.typ"
  include "/notes/parts/16-theoretical-computer-science/core/ch03-time-np-cook-levin.typ"
  include "/notes/parts/16-theoretical-computer-science/core/ch04-space-hierarchy-counting.typ"
  include "/notes/parts/16-theoretical-computer-science/core/ch05-randomness-derandomization.typ"
  include "/notes/parts/16-theoretical-computer-science/core/ch06-interactive-proofs-pcp.typ"
  include "/notes/parts/16-theoretical-computer-science/core/ch07-algorithms-beyond-p.typ"
  include "/notes/parts/16-theoretical-computer-science/core/ch08-cryptography.typ"
  include "/notes/parts/16-theoretical-computer-science/core/ch09-quantum-computation.typ"
}

#let chapters() = core()

#let solutions() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/16-theoretical-computer-science/core/solution/ch01-automata-formal-languages.typ"
  include "/notes/parts/16-theoretical-computer-science/core/solution/ch02-boolean-circuits.typ"
  include "/notes/parts/16-theoretical-computer-science/core/solution/ch03-time-np-cook-levin.typ"
  include "/notes/parts/16-theoretical-computer-science/core/solution/ch04-space-hierarchy-counting.typ"
  include "/notes/parts/16-theoretical-computer-science/core/solution/ch05-randomness-derandomization.typ"
  include "/notes/parts/16-theoretical-computer-science/core/solution/ch06-interactive-proofs-pcp.typ"
  include "/notes/parts/16-theoretical-computer-science/core/solution/ch07-algorithms-beyond-p.typ"
  include "/notes/parts/16-theoretical-computer-science/core/solution/ch08-cryptography.typ"
  include "/notes/parts/16-theoretical-computer-science/core/solution/ch09-quantum-computation.typ"
}

#let extended(part: none) = {
  if part == none { division([Extended Notes]) } else { part-banner(part) }
  include "/notes/parts/16-theoretical-computer-science/extended/motivation.typ"
  include "/notes/parts/16-theoretical-computer-science/extended/reading-map.typ"
  counter(heading).update(0)
  counter(heading.where(level: 1)).update(0)
  include "/notes/parts/16-theoretical-computer-science/extended/ch01-boolean-fourier.typ"
  include "/notes/parts/16-theoretical-computer-science/extended/ch02-coding-theory.typ"
  include "/notes/parts/16-theoretical-computer-science/extended/ch03-communication-query.typ"
  include "/notes/parts/16-theoretical-computer-science/extended/ch04-learning-theory.typ"
  include "/notes/parts/16-theoretical-computer-science/extended/ch05-barriers-lower-bounds-algebraic.typ"
  include "/notes/parts/16-theoretical-computer-science/extended/ch06-algorithmic-game-theory.typ"
  include "/notes/parts/16-theoretical-computer-science/extended/ch07-lattice-cryptography.typ"
  include "/notes/parts/16-theoretical-computer-science/extended/ch08-quantum-info-complexity.typ"
  include "/notes/parts/16-theoretical-computer-science/extended/ch09-modern-cryptography-snarks-mpc-pairings.typ"
  include "/notes/parts/16-theoretical-computer-science/extended/ch10-fine-grained-flows-online-learning.typ"
}

#let references() = {
  show heading: set heading(numbering: none)
  include "/notes/parts/16-theoretical-computer-science/references.typ"
}

#let body() = {
  core()
  solutions()
  extended()
  references()
}

// Standalone entry point for Theoretical Computer Science.
#import "/notes/common/template.typ": math-notes, toc
#import "/notes/parts/16-theoretical-computer-science/content.typ": frontmatter, body

#show: math-notes.with(
  title: "Theoretical Computer Science",
  subtitle: "Automata, circuits, complexity, randomness, proofs, cryptography, quantum computation, and modern mathematical TCS",
  author: "Mathematics Notes",
  part: "Standalone course",
)

#toc(depth: 2)
#frontmatter()
#body()

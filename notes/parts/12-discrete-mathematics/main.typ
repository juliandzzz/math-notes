// Standalone entry point for the unnumbered Discrete Mathematics module.
// The content and solution sources are assembled in `content.typ`.

#import "/notes/common/template.typ": math-notes, toc
#import "/notes/parts/12-discrete-mathematics/content.typ": frontmatter, body

#show: math-notes.with(
  title: "Discrete Mathematics",
  subtitle: "Combinatorics, Probability, and Graph Algorithms",
  author: "dzz",
  part: "Standalone module",
)

#toc(depth: 2)
#frontmatter()
#body()

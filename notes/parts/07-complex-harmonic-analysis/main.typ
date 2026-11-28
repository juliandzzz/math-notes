// Standalone entry point for the Complex and Harmonic Analysis module.
// The content and selected solutions are assembled in `content.typ`.

#import "/notes/common/template.typ": math-notes, toc
#import "/notes/parts/07-complex-harmonic-analysis/content.typ": frontmatter, body

#show: math-notes.with(
  title: "Complex and Harmonic Analysis",
  subtitle: "Holomorphic Functions, Fourier Analysis, and PDE",
  author: "dzz",
  part: "Standalone module",
)

#toc(depth: 2)
#frontmatter()
#body()

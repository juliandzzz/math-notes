// Standalone entry point for the Probability, Stochastic Processes, and
// Mathematical Statistics course. The ordered content and selected solutions
// are assembled in `content.typ`.

#import "/notes/common/template.typ": math-notes, toc
#import "/notes/parts/11-probability-statistics/content.typ": frontmatter, body

#show: math-notes.with(
  title: "Probability and Statistics",
  subtitle: "Probability Spaces, Stochastic Processes, and Statistical Inference",
  author: "dzz",
  part: "Standalone module",
)

#toc(depth: 2)
#frontmatter()
#body()

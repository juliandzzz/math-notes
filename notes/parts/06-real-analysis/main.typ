// Standalone entry point for the Real Analysis and Measure Theory course.
// The ordered content is assembled in `content.typ`.

#import "/notes/common/template.typ": math-notes, toc
#import "/notes/parts/06-real-analysis/content.typ": frontmatter, body

#show: math-notes.with(
  title: "Real Analysis, Measure Theory, and Functional Analysis",
  subtitle: "Completeness, measure, integration, and functional analysis",
  author: "dzz",
  part: "Part VI \u{2014} Real Analysis, Measure Theory, and Functional Analysis",
)

#toc(depth: 2)
#frontmatter()
#body()
// Standalone entry point for Differential Geometry. The module is deliberately
// separate from the numbered Parts; its content composer owns the reading map,
// chapters, extended notes, and worked solutions.

#import "/notes/common/template.typ": math-notes, toc
#import "/notes/parts/09-differential-geometry/content.typ": frontmatter, body

#show: math-notes.with(
  title: "Geometry and Lie Theory",
  subtitle: "Manifolds, Forms, Connections and Curvature",
  author: "dzz",
  part: "Standalone course",
)

#toc(depth: 2)
#frontmatter()
#body()

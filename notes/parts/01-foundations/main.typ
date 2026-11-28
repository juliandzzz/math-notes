// Part I --- Logic, Proof and Type Theory.
//
// A thin standalone wrapper: it owns the document setup (cover, contents) and
// delegates every word of the Part to `content.typ`, which the complete book in
// `notes/main.typ` builds from as well. Do not add material here.

#import "/notes/common/template.typ": math-notes, toc
#import "/notes/parts/01-foundations/content.typ": frontmatter, body

#show: math-notes.with(
  title: "Foundations of Mathematics",
  subtitle: "Core notes for Part I, with extended notes and Lean 4 formalizations",
  author: "dzz",
  part: "Part I \u{2014} Foundations of Mathematics",
)

#toc(depth: 2)
#frontmatter()
#body()
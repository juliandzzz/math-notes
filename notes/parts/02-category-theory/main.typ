// Part II --- Category Theory and Universal Constructions.
//
// A thin standalone wrapper: it owns the document setup (cover, contents) and
// delegates every word of the Part to `content.typ`, which the complete book in
// `notes/main.typ` builds from as well. Do not add material here.

#import "/notes/common/template.typ": math-notes, toc
#import "/notes/parts/02-category-theory/content.typ": frontmatter, body

#show: math-notes.with(
  title: "Category Theory and Universal Constructions",
  subtitle: "Core notes for Part II, with extended notes and Lean 4 formalizations",
  author: "dzz",
  part: "Part II \u{2014} Category Theory and Universal Constructions",
)

#toc(depth: 2)
#frontmatter()
#body()
// Part IV --- Fundamental Mathematical Structures.
//
// A thin standalone wrapper: it owns the document setup (cover, contents) and
// delegates every word of the Part to `content.typ`, which the complete book in
// `notes/main.typ` builds from as well. Do not add material here.

#import "/notes/common/template.typ": math-notes, toc
#import "/notes/parts/04-algebra-representation/content.typ": frontmatter, body

#show: math-notes.with(
  title: "Algebra and Representation Theory",
  subtitle: "Core notes for Part IV, with extended notes and Lean 4 formalizations",
  author: "dzz",
  part: "Part IV \u{2014} Algebra and Representation Theory",
)

#toc(depth: 2)
#frontmatter()
#body()
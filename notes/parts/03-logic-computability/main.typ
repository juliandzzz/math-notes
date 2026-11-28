// Part III --- Computability and Type Theory.
//
// A thin standalone wrapper: it owns the document setup (cover, contents) and
// delegates every word of the Part to `content.typ`, which the complete book in
// `notes/main.typ` builds from as well. Do not add material here.

#import "/notes/common/template.typ": math-notes, toc
#import "/notes/parts/03-logic-computability/content.typ": frontmatter, body

#show: math-notes.with(
  title: "Computability and Type Theory",
  subtitle: "Computability, incompleteness, type theory, and Lean 4 formalizations",
  author: "dzz",
  part: "Part III \u{2014} Computability and Type Theory",
)

#toc(depth: 2)
#frontmatter()
#body()
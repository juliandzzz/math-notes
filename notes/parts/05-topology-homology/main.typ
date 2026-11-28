// Part V --- Structural Mathematics.
//
// A thin standalone wrapper: it owns the document setup (cover, contents) and
// delegates every word of the Part to `content.typ`, which the complete book in
// `notes/main.typ` builds from as well. Do not add material here.

#import "/notes/common/template.typ": math-notes, toc
#import "/notes/parts/05-topology-homology/content.typ": frontmatter, body

#show: math-notes.with(
  title: "Topology and Homological Algebra",
  subtitle: "Core notes on metric spaces, topology, homology and homological algebra",
  author: "dzz",
  part: "Part V \u{2014} Topology and Homological Algebra",
)

#toc(depth: 2)
#frontmatter()
#body()
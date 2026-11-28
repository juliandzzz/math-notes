// Commutative-diagram helpers shared by every Part that draws diagrams.
//
// Diagrams are LaTeX tikz-cd documents. Each one has a standalone source under
// notes/common/diagram/tex/, compiled into build/diagram/ by the `diagrams`
// recipe; a chapter places the figure with `dgm-img` and never runs LaTeX itself.
// The PDFs are vector output, so Typst embeds the Type 1 glyphs directly and
// nothing is rasterized.
//
// Why not draw them in Typst: the hand-written cetz engine that preceded this
// placed every node at `coordinate * spacing` and trimmed every arrow against
// the node's measured ink. That is the right model for a diagram whose
// coordinates are the author's, and the wrong one for a commutative diagram,
// whose coordinates are an artefact of how wide the labels happen to be: a node
// reading `U(op("Free") X)` pushed its column apart from its neighbors, and the
// same source needed a hand-tuned `spacing` per figure to look right. tikz-cd
// derives the grid from the cells and spaces rows and columns by fixed
// separations, which is what makes the figures consistent with one another.
// notes/common/diagram/DESIGN.md records the conversion and the deviations.
//
// The HTML edition reads the same figures from build/diagram/svg/: build.py
// exports every page of all.pdf as a standalone SVG named after the source stem,
// with a transparent background so a dark reader theme can invert it.
//
// A commutative diagram, read from its compiled PDF (print) or its sibling SVG
// (web).
//
// `name` is the diagram's file stem: the source path with `/` replaced by `-`,
// the `.typ` suffix dropped, and the line the figure starts on appended, so
// `notes/parts/02-category-theory/core/unit03-yoneda.typ:323` is `part2-core-unit03-yoneda-323`.
//
// The PDF lives in build/diagram/, which `just book` populates as a dependency:
// LaTeX is a build-time step, not something committed to the tree. The path is
// absolute (`/build/diagram/`) so it resolves against the build root, which is
// the repository root, whatever directory the chapter file sits in.
//
// The call sites used to read `cd(dgm(obj(..), arr(..)))`. `cd` was the
// unbreakable display block around an inline drawing; the PDF already is one
// rectangular piece of content, so `dgm-img` supplies that block itself and the
// call site keeps whatever `#figure` wrapper it had. A figure that carried a
// caption, a kind and a label still does, untouched: only its body changed.
#import "/build/diagram/index.typ": diagram-pages

// One diagram page, read from the compiled PDF. This is the print path, and the
// two call sites that use it directly (Part XII keeps a pair of figures side by
// side in a grid) read it in the web edition too: the figure is laid out as
// inline SVG there, so the page rasterizes at print size. Every other diagram
// goes through `dgm-img`, which serves the exported SVG directly on the web.
#let dgm-image(name) = image("/build/diagram/all.pdf", page: diagram-pages.at(name))

#let dgm-img(name) = context {
  if target() == "html" {
    // The web reader gets a plain semantic figure. The SVG is served from
    // /assets/diagrams/, which the site builder maps onto build/diagram/svg/.
    html.elem("figure", attrs: (class: "diagram"))[
      #html.elem("img", attrs: (
        src: "/assets/diagrams/" + name + ".svg",
        alt: "Diagram " + name,
        loading: "lazy",
      ))
    ]
  } else {
    block(
      width: 100%,
      breakable: false,
      above: 0.9em,
      below: 1em,
      align(center, dgm-image(name)),
    )
  }
}
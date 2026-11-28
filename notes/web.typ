// The web edition of the complete book: one bundle document per page.
//
//   typst compile --root . --features html,bundle -f bundle notes/web.typ build/web-raw
//
// The bundle is the whole book --- preface, all sixteen Parts' Core chapters and
// their Selected Solutions, all sixteen Parts' Extended Notes and their answers,
// and the reference appendices --- split into one document per chapter, per
// solutions chapter and per Part overview. Every document is a semantic HTML
// fragment (no page geometry, no print typography); `notes-builder` in
// `backend/crates/builder/` turns build/web-raw/ into build/web-data, the bundle
// served by `notes-server` and the frontend, and reads build/web-raw/
// book-structure.json for the navigation tree.
//
// Two invariants govern the composition:
//
// 1. The *content* and its order are the ones notes/main.typ publishes. The
//    bundle emits the Core chapters of all sixteen Parts first (each followed by
//    its Selected Solutions), then the Extended Notes of all sixteen Parts (each
//    followed by its answers and its reference list). That is exactly
//    main.typ's order, and it is what keeps the theorem, definition and example
//    counters identical between the print book and the web book: those counters
//    run over the whole work and are never reset per chapter. Each Part's heading
//    counter is reset where the Part's core() and extended() reset it in print,
//    so chapter and section numbers match too.
//
// 2. book-structure.json lists the pages in *reading* order: within a Part,
//    overview, Core chapters, Core solutions, Extended overview, Extended
//    chapters, Extended solutions, references. The bundle order and the reading
//    order differ only in where the Extended blocks sit; the page set is the
//    same.
//
// The per-page bodies are thin: they reproduce the include lists and the
// presentation rules of each Part's content.typ, without its composition
// wrappers (which exist to place page breaks and Part banners in print). Chapter
// titles are read from each chapter's own level-1 heading, so a retitled chapter
// cannot leave a stale navigation label behind.

#import "/notes/common/template.typ": web-book, division, solutions-chapter

// The bundle path of a page: strip the `.typ` suffix from the file stem.
#let stem(path) = path.split("/").last().trim(".typ", at: end)

// The text of a chapter's level-1 heading, used as the page title.
//
// A heading line reads `= Universal Properties and Yoneda <co2-unit-yoneda>`:
// the trailing label is markup, not title text, and the math delimiters of a
// title such as `$L^p$ Spaces` are print notation. Both are removed so the
// title can serve as plain text in <title> and in book-structure.json.
#let first-heading(path) = {
  for line in read(path).split("\n") {
    if line.starts-with("= ") {
      let text = line.slice(2).trim()
      if text.ends-with(">") {
        // Everything before the label opener; a heading carries one label, and
        // no chapter title contains an angle bracket of its own.
        let segments = text.split("<")
        text = segments.slice(0, segments.len() - 1).join("<").trim()
      }
      text = text.replace(regex("#\\(\"\\\\u\\{([0-9A-Fa-f]+)\\}\"\\)"), m => {
        str.from-unicode(int(m.captures.at(0), base: 16))
      })
      text = text.replace("---", "\u{2014}").replace("--", "\u{2013}")
      return text.replace("$", "")
    }
  }
  panic("web.typ: " + path + " has no level-1 heading to use as a page title")
}

// Reset the chapter and section counters, as a Part's core()/extended() do.
#let reset-counters() = {
  counter(heading).update(0)
  counter(heading.where(level: 1)).update(0)
}

// One page: its bundle path (without `.html`), its title, the division it
// belongs to (the values in book-structure.json), the chapter number it prints
// or `none` outside the numbered chapters, and the content.
//
// The content is positional because it is the function's last parameter: Typst
// hands a trailing content block to it, and a trailing parameter cannot be
// passed by name.
#let web-page(slug, title, division, content, chapter_num: none) = (
  slug: slug,
  title: title,
  division: division,
  chapter_num: chapter_num,
  content: content,
)

// The numbered chapters of one division. `paths` are Part-relative source
// paths; `division` is `core` or `extended`. Only the first chapter resets the
// heading counter, which is where the Part's composition function resets it.
#let chapter-pages(part, paths, division) = {
  let pages = ()
  for pair in paths.enumerate() {
    let index = pair.at(0)
    let path = pair.at(1)
    let full = part.dir + "/" + path
    pages.push(web-page(
      part.id + "/" + division + "/" + stem(path),
      first-heading(full),
      division,
      if index == 0 {
        () => {
          reset-counters()
          include full
        }
      } else {
        () => {
          include full
        }
      },
      chapter_num: index + 1,
    ))
  }
  pages
}

// A Part's opening sections: the Reading Map and the Notation summary. Both are
// unnumbered and outside the chapter counter. Part XIV and Part XV author this
// overview with ordinary `=`/`==` headings, so the page suppresses heading
// numbering for every Part; for the others the rule is a no-op.
#let overview-page(part) = web-page(
  part.id + "/overview",
  "Overview",
  "frontmatter",
  () => {
    division([Overview])
    show heading: set heading(numbering: none, outlined: false)
    for path in part.overview {
      let full = part.dir + "/" + path
      include full
    }
  },
)

// A Selected Solutions chapter: the answers to one division's exercises, in the
// order the division's composition function includes them. `division` is
// `solutions` or `solutions-extended` and doubles as the page slug; the title is
// the chapter's own heading, the same in both. Its sections are unnumbered, so
// each answer keeps the exercise number it answers.
#let solutions-page(part, paths, division) = web-page(
  part.id + "/" + division,
  "Selected Solutions",
  division,
  () => {
    solutions-chapter()
    show heading.where(level: 2): set heading(numbering: none)
    for path in paths {
      let full = part.dir + "/" + path
      include full
    }
  },
)

// A Part's Extended division: the division banner, the Extended overview
// (motivation, reading map, and notation when the Part has one), then one page
// per note, then the answers when the Part has some.
#let extended-pages(part) = {
  let pages = ()
  if part.extended.len() == 0 {
    return pages
  }
  pages.push(web-page(
    part.id + "/extended/overview",
    "Overview",
    "extended",
    () => {
      division([Overview])
      show heading: set heading(numbering: none, outlined: false)
      for path in part.extended_overview {
        let full = part.dir + "/" + path
        include full
      }
    },
  ))
  pages += chapter-pages(part, part.extended, "extended")
  if part.solutions_extended.len() > 0 {
    pages.push(solutions-page(part, part.solutions_extended, "solutions-extended"))
  }
  pages
}

// A Part's reference appendix: the Part's bibliography set unnumbered, as a
// standalone Part prints it. Its own level-1 heading ("References and
// provenance", "Bibliography") is the page title, so no banner precedes it.
#let references-page(part) = web-page(
  part.id + "/references",
  first-heading(part.dir + "/references.typ"),
  "references",
  () => {
    show heading: set heading(numbering: none)
    let full = part.dir + "/references.typ"
    include full
  },
)

// A Part's pages in reading order, the order book-structure.json lists them in.
#let part-pages(part) = {
  let pages = (overview-page(part),)
  pages += chapter-pages(part, part.core, "core")
  if part.solutions.len() > 0 {
    pages.push(solutions-page(part, part.solutions, "solutions"))
  }
  pages += extended-pages(part)
  if part.references {
    pages.push(references-page(part))
  }
  pages
}

// -- The Parts ---------------------------------------------------------------
// Each Part's page sources, in the order its content.typ includes them. The
// paths are Part-relative; `dir` is the Part's source directory.
#let parts = (
  (
    id: "part01",
    number: "I",
    title: "Foundations of Mathematics",
    dir: "/notes/parts/01-foundations",
    overview: (
      "frontmatter/motivation.typ",
      "frontmatter/reading-map.typ",
      "frontmatter/notation.typ",
    ),
    core: (
      "core/01-logic-proof.typ",
      "core/02-sets-constructions.typ",
      "core/03-relations-orders.typ",
      "core/04-functions-mappings.typ",
      "core/05-induction-recursion-types.typ",
      "core/06-operations-structures.typ",
      "core/07-formal-languages.typ",
      "core/08-proof-systems.typ",
    ),
    solutions: (
      "core/solution/01-logic-proof.typ",
      "core/solution/02-sets-constructions.typ",
      "core/solution/03-relations-orders.typ",
      "core/solution/04-functions-mappings.typ",
      "core/solution/05-induction-recursion-types.typ",
      "core/solution/06-operations-structures.typ",
      "core/solution/07-formal-languages.typ",
      "core/solution/08-proof-systems.typ",
    ),
    extended_overview: (
      "extended/motivation.typ",
      "extended/reading-map.typ",
      "extended/notation.typ",
    ),
    extended: (
      "extended/ch01-inductive-types.typ",
      "extended/ch02-cardinal-ordinal.typ",
      "extended/ch03-model-theory.typ",
      "extended/ch04-proof-theory.typ",
    ),
    solutions_extended: (
      "extended/solution/ch01-inductive-types.typ",
      "extended/solution/ch02-cardinal-ordinal.typ",
      "extended/solution/ch03-model-theory.typ",
      "extended/solution/ch04-proof-theory.typ",
    ),
    references: true,
  ),
  (
    id: "part02",
    number: "II",
    title: "Category Theory and Universal Constructions",
    dir: "/notes/parts/02-category-theory",
    overview: (
      "frontmatter/motivation.typ",
      "frontmatter/reading-map.typ",
      "frontmatter/notation.typ",
    ),
    core: (
      "core/ch01-categories.typ",
      "core/ch02-functors.typ",
      "core/ch03-yoneda.typ",
      "core/ch04-limits.typ",
      "core/ch05-adjunctions.typ",
      "core/ch06-lean.typ",
    ),
    solutions: (
      "core/solution/ch01-categories.typ",
      "core/solution/ch02-functors.typ",
      "core/solution/ch03-yoneda.typ",
      "core/solution/ch04-limits.typ",
      "core/solution/ch05-adjunctions.typ",
      "core/solution/ch06-lean.typ",
    ),
    extended_overview: (
      "extended/motivation.typ",
      "extended/reading-map.typ",
      "extended/notation.typ",
    ),
    extended: (
      "extended/ch01-foundations.typ",
      "extended/ch02-limits.typ",
      "extended/ch03-adjunctions.typ",
      "extended/ch04-monads.typ",
      "extended/ch05-kan.typ",
      "extended/ch06-order-theory.typ",
      "extended/ch07-monoidal-fusion-tqft.typ",
      "extended/ch08-derived-model-infinity-hott.typ",
    ),
    solutions_extended: (
      "extended/solution/ch06-order-theory.typ",
    ),
    references: true,
  ),
  (
    id: "part03",
    number: "III",
    title: "Computability and Type Theory",
    dir: "/notes/parts/03-logic-computability",
    overview: (
      "frontmatter/motivation.typ",
      "frontmatter/reading-map.typ",
      "frontmatter/notation.typ",
    ),
    core: (
      "core/ch01-arithmetic.typ",
      "core/ch02-computability.typ",
      "core/ch03-incompleteness.typ",
      "core/ch04-undecidability.typ",
      "core/ch05-lambda-types.typ",
      "core/ch06-lean.typ",
    ),
    solutions: (
      "core/solution/ch03-incompleteness.typ",
      "core/solution/ch04-undecidability.typ",
      "core/solution/ch05-lambda-types.typ",
      "core/solution/ch06-lean.typ",
    ),
    extended_overview: (
      "extended/motivation.typ",
      "extended/reading-map.typ",
      "extended/notation.typ",
    ),
    extended: (
      "extended/ch01-type-theory.typ",
      "extended/ch02-lean-advanced.typ",
      "extended/ch03-lawvere-curry-howard-lambek.typ",
      "extended/ch04-pl-semantics-verification.typ",
    ),
    solutions_extended: (
      "extended/solution/ch01-type-theory.typ",
      "extended/solution/ch02-lean-advanced.typ",
    ),
    references: true,
  ),
  (
    id: "part04",
    number: "IV",
    title: "Algebra and Representation Theory",
    dir: "/notes/parts/04-algebra-representation",
    overview: (
      "frontmatter/motivation.typ",
      "frontmatter/reading-map.typ",
      "frontmatter/notation.typ",
    ),
    core: (
      "core/ch01-algebraic-structures.typ",
      "core/ch02-rings-fields.typ",
      "core/ch03-modules-vector-spaces.typ",
      "core/ch04-field-extensions-galois.typ",
      "core/ch05-linear-operators.typ",
      "core/ch06-representation.typ",
    ),
    solutions: (
      "core/solution/ch01-algebraic-structures.typ",
      "core/solution/ch02-rings-fields.typ",
      "core/solution/ch03-modules-vector-spaces.typ",
      "core/solution/ch04-field-extensions-galois.typ",
      "core/solution/ch05-linear-operators.typ",
      "core/solution/ch06-representation.typ",
    ),
    extended_overview: (
      "extended/motivation.typ",
      "extended/reading-map.typ",
      "extended/notation.typ",
    ),
    extended: (
      "extended/ch01-groups.typ",
      "extended/ch02-modules.typ",
      "extended/ch03-infinite-dimensional.typ",
      "extended/ch04-universal-algebra.typ",
      "extended/ch05-infinite-lie-voa-quantum-groups.typ",
      "extended/ch06-noncompact-lie-superalgebras-conformal.typ",
    ),
    solutions_extended: (
      "extended/solution/ch04-universal-algebra.typ",
    ),
    references: true,
  ),
  (
    id: "part05",
    number: "V",
    title: "Topology and Homological Algebra",
    dir: "/notes/parts/05-topology-homology",
    overview: (
      "frontmatter/motivation.typ",
      "frontmatter/reading-map.typ",
      "frontmatter/notation.typ",
    ),
    core: (
      "core/ch01-metric-topological.typ",
      "core/ch02-synthesis.typ",
      "core/ch03-topology.typ",
      "core/ch04-homology.typ",
      "core/ch05-homological-algebra.typ",
    ),
    solutions: (
      "core/solution/ch01-metric-topological.typ",
      "core/solution/ch02-synthesis.typ",
      "core/solution/ch03-topology.typ",
      "core/solution/ch04-homology.typ",
      "core/solution/ch05-homological-algebra.typ",
    ),
    extended_overview: (
      "extended/motivation.typ",
      "extended/reading-map.typ",
      "extended/notation.typ",
    ),
    extended: (
      "extended/ch01-higher-homotopy.typ",
      "extended/ch02-lean.typ",
      "extended/ch03-derived-functors.typ",
      "extended/ch04-categorical-interpretations.typ",
      "extended/ch05-condensed-mathematics.typ",
      "extended/ch06-k-theory-cobordism-diff-cohomology.typ",
    ),
    solutions_extended: (),
    references: true,
  ),
  (
    id: "part06",
    number: "VI",
    title: "Real Analysis, Measure Theory, and Functional Analysis",
    dir: "/notes/parts/06-real-analysis",
    overview: (
      "frontmatter/motivation.typ",
      "frontmatter/reading-map.typ",
      "frontmatter/notation.typ",
    ),
    core: (
      "core/ch01-real-foundations.typ",
      "core/ch02-limits-continuity.typ",
      "core/ch03-differentiation.typ",
      "core/ch04-riemann-integration.typ",
      "core/ch05-measure-spaces.typ",
      "core/ch06-measure-constructions.typ",
      "core/ch07-lebesgue-integration.typ",
      "core/ch08-functional-analysis.typ",
      "core/ch09-lp-radon-nikodym.typ",
    ),
    solutions: (
      "core/solution/ch01-real-foundations.typ",
      "core/solution/ch02-limits-continuity.typ",
      "core/solution/ch03-differentiation.typ",
      "core/solution/ch04-riemann-integration.typ",
      "core/solution/ch05-measure-spaces.typ",
      "core/solution/ch06-measure-constructions.typ",
      "core/solution/ch07-lebesgue-integration.typ",
      "core/solution/ch08-functional-analysis.typ",
      "core/solution/ch09-lp-radon-nikodym.typ",
    ),
    extended_overview: (
      "extended/motivation.typ",
      "extended/reading-map.typ",
    ),
    extended: (
      "extended/ch01-convergence.typ",
      "extended/ch03-differentiation-measures.typ",
      "extended/ch04-operator-theory.typ",
      "extended/ch05-lp-spaces.typ",
      "extended/ch06-operator-methods.typ",
      "extended/ch07-separation-metrization.typ",
      "extended/ch08-gelfand-duality.typ",
      "extended/ch09-modular-theory-quantum-info.typ",
      "extended/ch10-noncommutative-geometry.typ",
      "extended/ch11-rigorous-qm-scattering.typ",
    ),
    solutions_extended: (
      "extended/solution/ch01-convergence.typ",
      "extended/solution/ch03-differentiation-measures.typ",
    ),
    references: true,
  ),
  (
    id: "part07",
    number: "VII",
    title: "Complex and Harmonic Analysis",
    dir: "/notes/parts/07-complex-harmonic-analysis",
    overview: (
      "frontmatter/motivation.typ",
      "frontmatter/reading-map.typ",
      "frontmatter/notation.typ",
    ),
    core: (
      "core/ch01-holomorphic-functions.typ",
      "core/ch02-cauchy-and-residues.typ",
      "core/ch03-conformal-and-harmonic.typ",
      "core/ch04-fourier-series.typ",
      "core/ch05-fourier-transform.typ",
      "core/ch06-distributions-and-sobolev.typ",
    ),
    solutions: (
      "core/solution/ch01-holomorphic-functions.typ",
      "core/solution/ch02-cauchy-and-residues.typ",
      "core/solution/ch03-conformal-and-harmonic.typ",
      "core/solution/ch04-fourier-series.typ",
      "core/solution/ch05-fourier-transform.typ",
      "core/solution/ch06-distributions-and-sobolev.typ",
    ),
    extended_overview: (
      "extended/motivation.typ",
      "extended/reading-map.typ",
    ),
    extended: (
      "extended/ch01-spectral-pde.typ",
      "extended/ch02-singular-integrals.typ",
      "extended/ch03-microlocal-calculus.typ",
      "extended/ch04-abstract-harmonic-analysis.typ",
      "extended/ch05-riemann-surfaces-uniformization.typ",
      "extended/ch06-scv-kahler-geometry.typ",
    ),
    solutions_extended: (
      "extended/solution/ch01-spectral-pde.typ",
      "extended/solution/ch02-singular-integrals.typ",
      "extended/solution/ch03-microlocal-calculus.typ",
    ),
    references: true,
  ),
  (
    id: "part08",
    number: "VIII",
    title: "Differential Equations and Dynamics",
    dir: "/notes/parts/08-differential-equations",
    overview: (
      "frontmatter/motivation.typ",
      "frontmatter/reading-map.typ",
      "frontmatter/notation.typ",
    ),
    core: (
      "core/ch01-ode.typ",
      "core/ch02-dynamics.typ",
      "core/ch03-variational.typ",
      "core/ch04-pde.typ",
    ),
    solutions: (
      "core/solution/ch01-ode.typ",
      "core/solution/ch02-dynamics.typ",
      "core/solution/ch03-variational.typ",
      "core/solution/ch04-pde.typ",
    ),
    extended_overview: (
      "extended/motivation.typ",
      "extended/reading-map.typ",
    ),
    extended: (
      "extended/ch01-fundamental-solutions-green-functions.typ",
      "extended/ch02-resolvents-semigroups-propagators.typ",
      "extended/ch03-energy-weak-formulations.typ",
      "extended/ch04-nonlinear-dispersive-hyperbolic.typ",
      "extended/ch05-hyperbolic-dynamics-kam.typ",
      "extended/ch06-modern-calculus-of-variations.typ",
      "extended/ch07-integrable-systems-solitons.typ",
      "extended/ch08-lorentzian-qft-aqft-anomalies.typ",
      "extended/ch09-mathematical-fluid-dynamics.typ",
    ),
    solutions_extended: (
      "extended/solution/ch01-fundamental-solutions-green-functions.typ",
      "extended/solution/ch02-resolvents-semigroups-propagators.typ",
      "extended/solution/ch03-energy-weak-formulations.typ",
      "extended/solution/ch04-nonlinear-dispersive-hyperbolic.typ",
    ),
    references: true,
  ),
  (
    id: "part09",
    number: "IX",
    title: "Geometry and Lie Theory",
    dir: "/notes/parts/09-differential-geometry",
    overview: (
      "frontmatter/motivation.typ",
      "frontmatter/reading-map.typ",
      "frontmatter/notation.typ",
    ),
    core: (
      "core/ch01-smooth-structures.typ",
      "core/ch08-lie-groups.typ",
      "core/ch02-forms-integration.typ",
      "core/ch03-bundles-connections.typ",
      "core/ch04-riemannian-geometry.typ",
      "core/ch05-curvature.typ",
      "core/ch06-flows-symmetries.typ",
      "core/ch07-de-rham.typ",
      "core/ch09-connections-synthesis.typ",
    ),
    solutions: (
      "core/solution/ch01-smooth-structures.typ",
      "core/solution/ch02-forms-integration.typ",
      "core/solution/ch03-bundles-connections.typ",
      "core/solution/ch04-riemannian-geometry.typ",
      "core/solution/ch05-curvature.typ",
      "core/solution/ch06-flows-symmetries.typ",
      "core/solution/ch07-de-rham.typ",
      "core/solution/ch09-connections-synthesis.typ",
    ),
    extended_overview: (
      "extended/motivation.typ",
      "extended/reading-map.typ",
      "extended/notation.typ",
    ),
    extended: (
      "extended/ch06-lie-representations.typ",
      "extended/ch01-geodesic-completeness.typ",
      "extended/ch02-curvature-theorems.typ",
      "extended/ch03-further-structures.typ",
      "extended/ch04-relativistic-spin-geometry.typ",
      "extended/ch05-geometric-mechanics-gauge.typ",
      "extended/ch07-index-theory-hodge-yang-mills.typ",
      "extended/ch08-bv-l-infinity-quantization.typ",
      "extended/ch09-morse-floer-moduli-geometric-flows.typ",
      "extended/ch10-mathematical-gr-holography.typ",
    ),
    solutions_extended: (
      "extended/solution/ch01-geodesic-completeness.typ",
      "extended/solution/ch02-curvature-theorems.typ",
      "extended/solution/ch03-further-structures.typ",
      "extended/solution/ch04-relativistic-spin-geometry.typ",
      "extended/solution/ch05-geometric-mechanics-gauge.typ",
    ),
    references: true,
  ),
  (
    id: "part10",
    number: "X",
    title: "Number Theory and Arithmetic Geometry",
    dir: "/notes/parts/10-algebraic-geometry",
    overview: (
      "frontmatter/motivation.typ",
      "frontmatter/reading-map.typ",
      "frontmatter/notation.typ",
      "frontmatter/ant-reading-map.typ",
      "frontmatter/ant-notation.typ",
    ),
    core: (
      "core/ch01-ideals-spectrum.typ",
      "core/ch02-localization.typ",
      "core/ch03-noetherian-nakayama.typ",
      "core/ch04-tensor-exactness.typ",
      "core/ch05-integral-dimension-primary.typ",
      "core/ch06-affine-varieties.typ",
      "core/ch07-sheaves-schemes.typ",
      "core/ch08-projective.typ",
      "core/ant-ch01-number-fields.typ",
      "core/ant-ch02-trace-discriminant.typ",
      "core/ant-ch03-dedekind-ideals.typ",
      "core/ant-ch06-valuations-local-fields.typ",
      "core/ant-ch04-prime-splitting.typ",
      "core/ant-ch05-class-groups-units.typ",
    ),
    solutions: (
      "core/solution/ch01-ideals-spectrum.typ",
      "core/solution/ch02-localization.typ",
      "core/solution/ch03-noetherian-nakayama.typ",
      "core/solution/ch04-tensor-exactness.typ",
      "core/solution/ch05-integral-dimension-primary.typ",
      "core/solution/ch06-affine-varieties.typ",
      "core/solution/ch07-sheaves-schemes.typ",
      "core/solution/ch08-projective.typ",
      "core/solution/ant-ch01-number-fields.typ",
      "core/solution/ant-ch02-trace-discriminant.typ",
      "core/solution/ant-ch03-dedekind-ideals.typ",
      "core/solution/ant-ch06-valuations-local-fields.typ",
      "core/solution/ant-ch04-prime-splitting.typ",
      "core/solution/ant-ch05-class-groups-units.typ",
    ),
    extended_overview: (
      "extended/motivation.typ",
      "extended/reading-map.typ",
    ),
    extended: (
      "extended/ch01-scheme-constructions.typ",
      "extended/ch02-grothendieck-galois.typ",
      "extended/ch03-analytic-number-theory-l-functions.typ",
      "extended/ch04-elliptic-curves-arithmetic.typ",
      "extended/ch05-twistors-positive-geometry-amplitudes.typ",
      "extended/ch06-sheaf-cohomology-riemann-roch-etale.typ",
      "extended/ch07-class-field-theory-langlands.typ",
    ),
    solutions_extended: (),
    references: true,
  ),
  (
    id: "part11",
    number: "XI",
    title: "Probability and Statistics",
    dir: "/notes/parts/11-probability-statistics",
    overview: (
      "frontmatter/motivation.typ",
      "frontmatter/reading-map.typ",
      "frontmatter/notation.typ",
    ),
    core: (
      "core/ch01-probability.typ",
      "core/ch02-stochastic-processes.typ",
      "core/ch03-mathematical-statistics.typ",
    ),
    solutions: (
      "core/solution/ch01-probability.typ",
      "core/solution/ch02-stochastic-processes.typ",
      "core/solution/ch03-mathematical-statistics.typ",
    ),
    extended_overview: (
      "extended/motivation.typ",
      "extended/reading-map.typ",
      "extended/notation.typ",
    ),
    extended: (
      "extended/ch01-ergodic-large-deviations-fields.typ",
      "extended/ch02-categorical-probability.typ",
      "extended/ch03-information-theory-geometry.typ",
      "extended/ch04-high-dim-prob-random-matrices.typ",
      "extended/ch05-euclidean-qft-rg-supergeometry.typ",
      "extended/ch06-free-prob-weingarten-tensors.typ",
      "extended/ch07-sle-singular-spde.typ",
      "extended/ch08-stochastic-calculus-malliavin.typ",
      "extended/ch09-rigorous-stat-mech-cft.typ",
    ),
    solutions_extended: (
      "extended/solution/ch01-ergodic-large-deviations-fields.typ",
    ),
    references: true,
  ),
  (
    id: "part12",
    number: "XII",
    title: "Discrete Mathematics",
    dir: "/notes/parts/12-discrete-mathematics",
    overview: (
      "frontmatter/motivation.typ",
      "frontmatter/reading-map.typ",
      "frontmatter/notation.typ",
    ),
    core: (
      "core/ch01-combinatorics.typ",
      "core/ch02-graph.typ",
      "core/ch03-asymptotic-enumeration.typ",
      "core/ch04-extremal.typ",
      "core/ch05-probabilistic-combinatorics.typ",
      "core/ch06-random-graphs.typ",
      "core/ch07-coloring-planarity-connectivity.typ",
      "core/ch08-spectral-graph-theory.typ",
      "core/ch09-advanced-treewidth.typ",
      "core/ch10-distributed-models.typ",
      "core/ch11-symmetry-breaking.typ",
      "core/ch12-locality-lower-bounds.typ",
    ),
    solutions: (
      "core/solution/ch01-combinatorics.typ",
      "core/solution/ch02-graph.typ",
      "core/solution/ch03-asymptotic-enumeration.typ",
      "core/solution/ch04-extremal.typ",
      "core/solution/ch05-probabilistic-combinatorics.typ",
      "core/solution/ch06-random-graphs.typ",
      "core/solution/ch07-coloring-planarity-connectivity.typ",
      "core/solution/ch08-spectral-graph-theory.typ",
      "core/solution/ch09-advanced-treewidth.typ",
      "core/solution/ch10-distributed-models.typ",
      "core/solution/ch11-symmetry-breaking.typ",
      "core/solution/ch12-locality-lower-bounds.typ",
    ),
    extended_overview: (
      "extended/motivation.typ",
      "extended/reading-map.typ",
    ),
    extended: (
      "extended/ch01-species-and-matroids.typ",
      "extended/ch02-additive-combinatorics.typ",
      "extended/ch03-graph-limits-regularity.typ",
      "extended/ch04-async-distributed-bft-topology.typ",
    ),
    solutions_extended: (),
    references: true,
  ),
  (
    id: "part13",
    number: "XIII",
    title: "Numerical Analysis and Scientific Computing",
    dir: "/notes/parts/13-numerical-analysis",
    overview: (
      "frontmatter/motivation.typ",
      "frontmatter/reading-map.typ",
      "frontmatter/notation.typ",
    ),
    core: (
      "core/ch01-floating-point.typ",
      "core/ch02-conditioning-stability.typ",
      "core/ch03-roots.typ",
      "core/ch04-approximation.typ",
      "core/ch05-quadrature.typ",
      "core/ch06-linear-algebra.typ",
      "core/ch07-spectral-krylov.typ",
      "core/ch08-odes.typ",
      "core/ch09-pdes.typ",
    ),
    solutions: (
      "core/solution/ch01-floating-point.typ",
      "core/solution/ch02-conditioning-stability.typ",
      "core/solution/ch03-roots.typ",
      "core/solution/ch04-approximation.typ",
      "core/solution/ch05-quadrature.typ",
      "core/solution/ch06-linear-algebra.typ",
      "core/solution/ch07-spectral-krylov.typ",
      "core/solution/ch08-odes.typ",
      "core/solution/ch09-pdes.typ",
    ),
    extended_overview: (
      "extended/motivation.typ",
      "extended/reading-map.typ",
      "extended/notation.typ",
    ),
    extended: (
      "extended/ch01-computational-physics.typ",
      "extended/ch02-finite-element-exterior-calculus.typ",
      "extended/ch03-randomized-nla-inverse-problems.typ",
    ),
    solutions_extended: (
      "extended/solution/ch01-computational-physics.typ",
    ),
    references: true,
  ),
  (
    id: "part14",
    number: "XIV",
    title: "Optimization and Optimal Control",
    dir: "/notes/parts/14-optimization-control",
    overview: (
      "frontmatter/motivation.typ",
      "frontmatter/reading-map.typ",
      "frontmatter/notation.typ",
    ),
    core: (
      "core/ch01-convex-geometry.typ",
      "core/ch02-optimality.typ",
      "core/ch03-duality-kkt.typ",
      "core/ch04-algorithms.typ",
      "core/ch05-linear-programming.typ",
      "core/ch06-integer-networks.typ",
      "core/ch07-dynamic-programming.typ",
      "core/ch08-pontryagin-hjb.typ",
    ),
    solutions: (
      "core/solution/ch01-convex-geometry.typ",
      "core/solution/ch02-optimality.typ",
      "core/solution/ch03-duality-kkt.typ",
      "core/solution/ch04-algorithms.typ",
      "core/solution/ch05-linear-programming.typ",
      "core/solution/ch06-integer-networks.typ",
      "core/solution/ch07-dynamic-programming.typ",
      "core/solution/ch08-pontryagin-hjb.typ",
    ),
    extended_overview: (
      "extended/motivation.typ",
      "extended/reading-map.typ",
    ),
    extended: (
      "extended/ch01-categorical-geometric-optimization.typ",
      "extended/ch02-optimal-transport-wasserstein.typ",
      "extended/ch03-conic-sdp-minimax.typ",
    ),
    solutions_extended: (),
    references: true,
  ),
  (
    id: "part15",
    number: "XV",
    title: "Asymptotic Methods and Perturbation Theory",
    dir: "/notes/parts/15-asymptotic-methods",
    overview: (
      "frontmatter/motivation.typ",
      "frontmatter/reading-map.typ",
      "frontmatter/notation.typ",
    ),
    core: (
      "core/ch01-scales-and-uniformity.typ",
      "core/ch02-asymptotic-integrals.typ",
      "core/ch03-regular-singular-perturbations.typ",
      "core/ch04-boundary-layers-matching.typ",
      "core/ch05-multiple-scales-averaging.typ",
      "core/ch06-wkb-turning-points.typ",
    ),
    solutions: (
      "core/solution/ch01-scales-and-uniformity.typ",
      "core/solution/ch02-asymptotic-integrals.typ",
      "core/solution/ch03-regular-singular-perturbations.typ",
      "core/solution/ch04-boundary-layers-matching.typ",
      "core/solution/ch05-multiple-scales-averaging.typ",
      "core/solution/ch06-wkb-turning-points.typ",
    ),
    extended_overview: (
      "extended/motivation.typ",
      "extended/reading-map.typ",
    ),
    extended: (
      "extended/ch01-borel-resurgence.typ",
      "extended/ch02-geometric-singular-perturbation-homogenization.typ",
    ),
    solutions_extended: (),
    references: true,
  ),
  (
    id: "part16",
    number: "XVI",
    title: "Theoretical Computer Science",
    dir: "/notes/parts/16-theoretical-computer-science",
    overview: (
      "frontmatter/motivation.typ",
      "frontmatter/reading-map.typ",
      "frontmatter/notation.typ",
    ),
    core: (
      "core/ch01-automata-formal-languages.typ",
      "core/ch02-boolean-circuits.typ",
      "core/ch03-time-np-cook-levin.typ",
      "core/ch04-space-hierarchy-counting.typ",
      "core/ch05-randomness-derandomization.typ",
      "core/ch06-interactive-proofs-pcp.typ",
      "core/ch07-algorithms-beyond-p.typ",
      "core/ch08-cryptography.typ",
      "core/ch09-quantum-computation.typ",
    ),
    solutions: (
      "core/solution/ch01-automata-formal-languages.typ",
      "core/solution/ch02-boolean-circuits.typ",
      "core/solution/ch03-time-np-cook-levin.typ",
      "core/solution/ch04-space-hierarchy-counting.typ",
      "core/solution/ch05-randomness-derandomization.typ",
      "core/solution/ch06-interactive-proofs-pcp.typ",
      "core/solution/ch07-algorithms-beyond-p.typ",
      "core/solution/ch08-cryptography.typ",
      "core/solution/ch09-quantum-computation.typ",
    ),
    extended_overview: (
      "extended/motivation.typ",
      "extended/reading-map.typ",
    ),
    extended: (
      "extended/ch01-boolean-fourier.typ",
      "extended/ch02-coding-theory.typ",
      "extended/ch03-communication-query.typ",
      "extended/ch04-learning-theory.typ",
      "extended/ch05-barriers-lower-bounds-algebraic.typ",
      "extended/ch06-algorithmic-game-theory.typ",
      "extended/ch07-lattice-cryptography.typ",
      "extended/ch08-quantum-info-complexity.typ",
      "extended/ch09-modern-cryptography-snarks-mpc-pairings.typ",
      "extended/ch10-fine-grained-flows-online-learning.typ",
    ),
    solutions_extended: (),
    references: true,
  ),
)

// -- The bundle --------------------------------------------------------------
// Every page the bundle emits, in printing order (see the file comment).
#let bundle-pages = {
  let pages = (
    web-page("preface", "Preface", "frontmatter", () => {
      include "/notes/frontmatter/preface.typ"
    }),
  )
  // Core Notes: all sixteen Parts in curriculum order, each followed by its
  // answers.
  for part in parts {
    pages.push(overview-page(part))
    pages += chapter-pages(part, part.core, "core")
    if part.solutions.len() > 0 {
      pages.push(solutions-page(part, part.solutions, "solutions"))
    }
  }
  // Extended Notes: all sixteen Parts in order, each followed by its answers and
  // its reference list.
  for part in parts {
    pages += extended-pages(part)
    if part.references {
      pages.push(references-page(part))
    }
  }
  pages
}

// The navigation tree the site builder reads: the book's identity, the preface,
// and one entry per Part with its pages in reading order.
#let structure = (
  title: "Mathematics Notes",
  subtitle: "Logic, structures, analysis, geometry, and computation",
  preface: (slug: "preface", title: "Preface"),
  parts: parts.map(part => (
    id: part.id,
    number: part.number,
    title: part.title,
    pages: part-pages(part).map(page => (
      slug: page.slug,
      title: page.title,
      division: page.division,
      chapter_num: page.chapter_num,
    )),
  )),
)

// One document per page. `web-book` installs the semantic rules; the page
// content reproduces its Part's include list.
#for page in bundle-pages {
  document(page.slug + ".html", title: page.title)[
    #show: web-book
    #(page.content)()
  ]
}

#asset("book-structure.json", json.encode(structure))

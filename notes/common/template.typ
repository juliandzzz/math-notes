// Shared book engine: book layout, numbered environments, and table style for
// every entry point.
//
// The generic layout is a vendored build of bookly 5.2.0 (notes/common/book/);
// only project-specific glue is kept here.
//
//   book engine    --- book layout, title page, Part pages, headings, page
//                    numbering and contents (see notes/common/book/DESIGN.md)
//   theorion 0.6.0 --- numbered environments and proofs
//   booktyps 0.1.0 --- booktabs-style tables
//   curryst 0.6.0  --- proof trees, re-exported for the chapters that need them
//   code engine    --- code blocks: line numbers, language tag, tinted background
//                    (see notes/common/code/DESIGN.md)
//
// Both the complete book (`notes/main.typ`) and the standalone Part entrypoints
// (`notes/parts/NN-theme/main.typ`) derive their document structure from this file.
// Part-local presentation rules do not live here; they are block-scoped inside
// each Part's composition functions.
//
// Each numbered environment counts in its own flat sequence over the whole book
// --- Definition 1, 2, 3... / Theorem 1, 2, 3... --- with theorem, proposition, lemma and
// corollary sharing one sequence. Cross-references such as @ch01-thm-soundness
// therefore resolve to "Theorem 12" automatically, whatever chapter it is in.

#import "book/lib.typ": (
  book,
  default-colors,
  states,
  tableofcontents,
  main-matter,
)
#import "book/headings.typ": reset-counters
// Numbered environments: a vendored, flat-counter build of theorion's frame
// machinery (see notes/common/frames/). Upstream resolves every number by
// querying all headings before it, which is quadratic over a book this size.
#import "frames/lib.typ": richer-counter, make-frame, render-fn, statement-lead, indent-repairer, indent-fakepar
// `plain-text` turns an environment title into the string the web edition puts
// in a `data-title` attribute; the print edition never needs it.
#import "frames/frame.typ": plain-text
// Table rules. booktyps reads a table's own structure --- a heavy rule above and
// below, a light one under `table.header` --- so the book gets booktabs-style
// three-line tables from the table's own markup, with no hand-written stroke
// function and no vertical rules. Applied once, in `_setup` below.
#import "@preview/booktyps:0.1.0": booktabs
// Proof trees. Re-exported so that a chapter needs only one import line.
#import "@preview/curryst:0.6.0": rule, rule-set, prooftree
// Code blocks. The vendored code engine (notes/common/code/) numbers lines and
// labels the language with a single-layer native grid (no nested grids, zero
// `measure()` or `context layout` calls). Applied once as the block-`raw` show rule
// in `_setup` below, so every code example is rendered consistently and quickly.
#import "/notes/common/code/lib.typ": code-block

// The Part title of a standalone build, shown on its title page. The complete
// book passes its own cover text instead, so this default is what the Part I
// standalone cover uses.
#let part-title = "Part I \u{2014} Foundations of Mathematical Structures"

// -- Book configuration ------------------------------------------------------
// The vendored engine (notes/common/book/) supplies the page style, headings,
// figure numbering, contents and Part page. The only local deviation used to be
// the chapter heading rule: the book's body flows continuously and only Parts
// start a new page (a direct project requirement), so classic's page-breaking
// level-1 rule was replaced by one that keeps classic's typography but never
// breaks. That rule is now the engine's only level-1 rule, so no override is
// installed here.

// A Part's name as the contents lists it: "Part IV --- Algebra and Representation
// Theory". Read in context, because the word comes from the localization state.
#let _part-name(number, title) = [#states.localization.get().part #number --- #title]

// A Part's Roman number is supplied by the caller, not read from a live
// counter on the contents page. The hidden heading carries the static entry
// and its <book-part> label into the outline.
#let _part-page(title, number) = context {
  let is-m = states.is-mobile.get()
  let is-pad = states.is-ipad.get()
  set page(header: none, footer: none, numbering: none)
  set align(center + horizon)

  let title-size = if is-m or is-pad { 2.5em } else { 2.75em }
  block(width: 92%)[
    #set par(justify: false)
    #text(size: 1.05em, tracking: 0.05em, fill: states.colors.get().primary)[
      #states.localization.get().part #number
    ]
    #v(0.8em)
    #text(size: title-size, weight: "bold")[#title]
  ]

  show heading: none
  [#heading(numbering: none, _part-name(number, title)) <book-part>]
}

#let _colors = (primary: rgb("#2f4a6d"))

// The cover shares one composition across formats; only geometry and type
// scale depend on the paper profile.
#let _cover(subtitle, series, imprint) = context {
  let is-m = states.is-mobile.get()
  let is-pad = states.is-ipad.get()
  let paper = states.paper-size.get()
  let compact = is-m or is-pad or paper in ("ipad", "a5")
  let page-args = if is-m {
    (width: 158mm, height: 158mm * 730 / 393, margin: (x: 4mm, top: 6mm, bottom: 6mm))
  } else if paper == "a5" {
    (paper: "a5", margin: (x: 8mm, top: 12mm, bottom: 10mm))
  } else if is-pad or paper == "ipad" {
    (width: 158mm, height: 227mm, margin: (x: 10mm, top: 16mm, bottom: 14mm))
  } else {
    (paper: paper, margin: 2.5cm)
  }
  set page(..page-args, header: none, footer: none)
  set text(hyphenate: false)
  set par(justify: false)
  set align(center + horizon)

  let author = states.author.get()
  let accent = states.colors.get().primary
  let kicker = if series == none { imprint } else { series }
  block(width: 92%)[
    #if kicker != none [
      #text(size: 0.95em, tracking: 0.04em, fill: accent, kicker)
      #v(0.65em)
      #line(stroke: 0.55pt + accent, length: 27mm)
      #v(1.35em)
    ]
    #text(size: if compact { 2.45em } else { 2.7em }, weight: "bold", states.title.get())
    #if subtitle != none [
      #v(0.75em)
      #text(size: if compact { 1.1em } else { 1.25em }, subtitle)
    ]
    #let show-imprint = series != none and imprint != none
    #let show-author = author not in (none, "", [])
    #if show-imprint or show-author [
      #v(1.65em)
      #set text(size: 0.95em, fill: luma(75))
      #if show-imprint { imprint }
      #if show-imprint and show-author { linebreak() }
      #if show-author { author }
    ]
  ]
}

// -- Numbered environments (theorion, cosmos.simple) -------------------------
// Every kind counts in its own flat sequence, independent of the chapter it
// appears in. Theorem, proposition, lemma and corollary share one sequence.
#let _definition-counter = richer-counter(identifier: "math-notes-definition")
#let _theorem-counter = richer-counter(identifier: "math-notes-theorem")
#let _example-counter = richer-counter(identifier: "math-notes-example")
#let _exercise-counter = richer-counter(identifier: "math-notes-exercise")

#let (_definition-fig, _definition-box, definition, _show-definition) = make-frame(
  "definition",
  (en: "Definition"),
  counter: _definition-counter,
  numbering: "1",
  render: render-fn.with(style: "definition"),
)
#let (_theorem-fig, _theorem-box, theorem, _show-theorem) = make-frame(
  "theorem",
  (en: "Theorem"),
  counter: _theorem-counter,
  numbering: "1",
  render: render-fn,
)
#let (_proposition-fig, _proposition-box, proposition, _show-proposition) = make-frame(
  "proposition",
  (en: "Proposition"),
  counter: _theorem-counter,
  numbering: "1",
  render: render-fn,
)
#let (_lemma-fig, _lemma-box, lemma, _show-lemma) = make-frame(
  "lemma",
  (en: "Lemma"),
  counter: _theorem-counter,
  numbering: "1",
  render: render-fn,
)
#let (_corollary-fig, _corollary-box, corollary, _show-corollary) = make-frame(
  "corollary",
  (en: "Corollary"),
  counter: _theorem-counter,
  numbering: "1",
  render: render-fn,
)
#let (_example-fig, _example-box, example, _show-example) = make-frame(
  "example",
  (en: "Example"),
  counter: _example-counter,
  numbering: "1",
  render: render-fn.with(style: "remark"),
)
#let (_exercise-fig, _exercise-box, exercise, _show-exercise) = make-frame(
  "exercise",
  (en: "Exercise"),
  counter: _exercise-counter,
  numbering: "1",
  render: render-fn.with(style: "definition"),
)

// Unnumbered commentary. These keep their author-facing APIs (`remark(title,
// body)`, `key-idea(body)`) while sharing the Theorion renderers, so no custom
// colored card survives.
#let (_remark-counter, _remark-box, _remark-frame, _show-remark) = make-frame(
  "remark",
  (en: "Remark"),
  numbering: none,
  render: render-fn.with(style: "remark"),
)
#let remark(title, body) = _remark-box(title: title, body)

#let (_key-idea-counter, _key-idea-box, _key-idea-frame, _show-key-idea) = make-frame(
  "key-idea",
  (en: "Key idea"),
  numbering: none,
  render: render-fn.with(style: "definition"),
)
#let key-idea(body) = _key-idea-box(body)

#let (
  _reference-note-counter,
  _reference-note-box,
  _reference-note-frame,
  _show-reference-note,
) = make-frame(
  "reference-note",
  (en: "Reference"),
  numbering: none,
  render: render-fn.with(style: "remark"),
  // Print sets a reference note in a smaller size around the frame's content.
  // The wrapper is applied to the flattened frame body, which is exactly the
  // content tree the call-site wrapper used to produce; keeping it here leaves
  // the label on the figure, so the HTML edition can anchor the environment
  // section.
  wrapper: body => text(
    size: if states.is-mobile.get() or states.is-ipad.get() { 9pt } else { 9.5pt },
    body,
  ),
)
// The frame is returned directly, without a wrapper, so a label authored after
// the call binds to the figure itself. The print edition reapplies the smaller
// text size around the frame's flattened body (see the `wrapper` argument of the
// frame constructor), which is the same content tree as before.
#let reference-note(body) = _reference-note-box(body)

// Context aids: chapter-opening prerequisite contracts and inline recalls of
// earlier Core definitions when a later Part invokes them at long range.
#let (
  _prerequisites-counter,
  _prerequisites-box,
  _prerequisites-frame,
  _show-prerequisites,
) = make-frame(
  "prerequisites",
  (en: "Prerequisites"),
  numbering: none,
  render: render-fn.with(style: "definition"),
)
#let prerequisites(body) = _prerequisites-box(body)

#let (
  _recall-counter,
  _recall-box,
  _recall-frame,
  _show-recall,
) = make-frame(
  "recall",
  (en: "Recall"),
  numbering: none,
  render: render-fn.with(style: "remark"),
)
#let recall(..args) = {
  let pos = args.pos()
  if pos.len() == 1 {
    _recall-box(pos.first())
  } else {
    _recall-box(title: pos.at(0), pos.at(1))
  }
}

// -- Page and text setup, shared by every entry point ------------------------
// Wraps `body` in the book engine's page, text, heading, environment and table
// rules that every build shares.
#let _setup(
  title,
  subtitle,
  author,
  series,
  institution,
  target: auto,
  mobile: auto,
  ipad: auto,
  paper: auto,
  body,
) = {
  let resolved-target = if target != auto {
    target
  } else if mobile in (true, "true", "mobile") {
    "mobile"
  } else if ipad in (true, "true", "ipad") {
    "ipad"
  } else if sys.inputs.at("target", default: "") != "" {
    sys.inputs.at("target")
  } else if sys.inputs.at("mobile", default: "") in (true, "true", "mobile") {
    "mobile"
  } else if sys.inputs.at("ipad", default: "") in (true, "true", "ipad") {
    "ipad"
  } else {
    "desktop"
  }

  let is-m = resolved-target == "mobile"
  let is-pad = resolved-target == "ipad"

  let effective-paper = if paper != auto {
    paper
  } else if is-m {
    "mobile"
  } else if is-pad {
    "ipad"
  } else {
    "a4"
  }

  book(
    title: title,
    author: author,
    colors: _colors,
    title-page: _cover(subtitle, series, institution),
    paper: effective-paper,
    target: resolved-target,
    mobile: is-m,
    ipad: is-pad,
    main-matter({
      // No running heads: the engine's page rules print only the footer, so the
      // hydra query and per-page heading-counter display of bookly's classic
      // header are not part of the engine at all.

      // Keep the project's numbering: chapters print "1" and sections "1.1".
      // `main-matter` sets the bookly default "1.1." (with a trailing dot).
      set heading(numbering: "1.1")
      // The book does not number display equations; the equations are referenced
      // in prose, not by number, and numbering them would add a number to every
      // display in the book.
      set math.equation(numbering: none)
      // References use their target's own supplement ("Chapter 3", "Section 1.1",
      // "Theorem 12"); the engine disables supplements globally for refs.
      set ref(supplement: auto)
      show heading.where(level: 1): set heading(supplement: "Chapter")
      show heading.where(level: 2): set heading(supplement: "Section")

      // Lean snippets and every other `raw` run are set in Fira Code Nerd Font
      // Mono. The fallbacks matter: the mathlib notation `1` (identity morphism),
      // `\u{1D7ED}` (identity functor), `=>` (functor arrow), `\u{22D9}` (functor composition) and
      // the superscript `op` have no glyph in Fira Code, and without a fallback they
      // render as tofu boxes --- unreadable source in a PDF that still compiles.
      // `New Computer Modern Math` supplies all five.
      show raw: set text(font: (
        "FiraCode Nerd Font Mono",
        "New Computer Modern Mono",
        "New Computer Modern Math",
      ))

      // Code blocks (notes/common/code/). One renderer for every block of code: the
      // lines are numbered, the language tag of the `raw` element is printed as a quiet
      // tab, and the block sits on a light tint instead of a border. No rule frames the
      // block and no wrapper is needed around a snippet, so the Lean snippets and
      // the hand-written `lean`/`text` blocks in the chapters all come out alike.
      show raw.where(block: true): code-block.with(
        numbering: true,
        lang: true,
        background-color: luma(247),
        inset: if is-m or is-pad {
          (top: 0.3em, bottom: 0.3em, left: 0.5em, right: 0.5em)
        } else {
          (top: 0.32em, bottom: 0.32em, left: 0.6em, right: 0.6em)
        },
        radius: 0.2em,
      )

    // Numbered environments (theorion: cosmos.simple).
    show: _show-definition
    show: _show-theorem
    show: _show-proposition
    show: _show-lemma
    show: _show-corollary
    show: _show-example
    show: _show-exercise

    // Unnumbered commentary environments use the same Theorion renderers, so
    // they follow the same typography without a second rendering path.
    show: _show-remark
    show: _show-key-idea
    show: _show-reference-note
    show: _show-prerequisites
    show: _show-recall

    // Tables (booktyps). One rule for the whole book: three-line tables, read off
    // each table's own structure --- heavy rules above and below, a light rule under
    // `table.header`. No vertical rules, no shaded header band: the header is
    // distinguished by the light rule beneath it and by the bold header cells the
    // shared helpers in `notes/common/tables.typ` produce. A bold `table.header`
    // show rule cannot do that here, because the header's cells are laid out by
    // the table and a `set text` inside the header never reaches them. Any
    // per-table stroke or header fill left in a chapter source is superseded
    // here, so the whole book keeps one table look.
    show table: booktabs
    // Break long tables between rows, not inside a cell.
    show table.cell: set table.cell(fill: none, breakable: false)
    // Cells are set ragged. A justified cell in a narrow column opens word gaps
    // and hyphenates header words ("frag-ment"), which reads worse than the
    // ragged edge in a table.
    show table.cell: set par(justify: false, first-line-indent: 0em)

    body
  }),
)
}

// -- Parts and divisions -----------------------------------------------------
// A Part opens on a page of its own with Bookly's Part page and is listed in the
// contents by Bookly's Part heading. The weak break is a no-op when the previous
// content already ended a page (for example the contents page).
#let part-page(title, number) = {
  pagebreak(weak: true)
  _part-page(title, number)
  pagebreak()
}

// A division banner: "Preface", or "Extended Notes" inside a standalone Part,
// whose cover already names the Part. It is an unnumbered level-1 heading, so it
// is styled as an unnumbered chapter, and it starts on a fresh page, the way
// classic sets a chapter, while the numbered chapters themselves keep flowing. A
// web page is a document of its own already, so the break is print-only.
#let division(title) = context {
  if target() != "html" {
    pagebreak(weak: true)
  }
  heading(level: 1, numbering: none, title)
}

// A Part's Extended block in the second half of the complete book: a fresh page
// opened by the Part's own name, listed on the Part tier of the contents just as
// the Part page is in the first half. `part` is the Part's `part-info` pair.
#let part-banner(part) = context {
  pagebreak(weak: true)
  [#heading(level: 1, numbering: none, _part-name(part.number, part.title)) <book-part>]
}

// A Part's opening sections: the Reading Map and the Notation summary. They are
// unnumbered level-2 headings, so they take Bookly's section typography but do
// not enter the contents.
#let part-opening(title) = heading(level: 2, numbering: none, outlined: false, title)

// No QED state: bookkeeping for the symbol added an extra layout pass.
#let _print-proof(label, body) = {
  let lead = statement-lead([#emph(label).], body)
  block(width: 100%, inset: (top: 0.3em, bottom: 0.3em), indent-repairer(lead + body))
  indent-fakepar
}

#let proof(title: auto, body) = context {
  let label = if title == auto or title == none { [Proof] } else { title }
  if target() == "html" {
    html.elem(
      "div",
      attrs: (class: "env-proof", "data-kind": "proof", "data-title": plain-text(label)),
    )[#body]
  } else {
    _print-proof(label, body)
  }
}

#let proof-sketch(body) = proof(title: [Proof sketch], body)

// Continuation points for displays that exceed the PDF text measure. HTML
// keeps the equation on one scrollable MathML line.
#let pdf-math-break = context if target() == "paged" { linebreak() }
#let pdf-math-align = context if target() == "paged" { $&$.body }

// A derivation laid out as a proof tree (curryst). Centered on its own block, so
// it does not inherit the paragraph's justified indentation.
#let proof-tree(tree) = context {
  if target() == "html" {
    // Web: a derivation tree is laid out content, so it is exported as inline
    // SVG inside its own block. The print edition centers the same tree on the
    // page instead.
    html.elem("div", attrs: (class: "proof-tree"))[#html.frame(prooftree(tree))]
  } else {
    block(
      width: 100%,
      above: 0.85em,
      below: 1em,
      align(center, prooftree(tree)),
    )
  }
}

// A worked solution, cross-referenced to its exercise.
//
// The first parameter is the exercise label; it is named `exercise` rather than
// `target` so that the function body can consult the compile target.
#let solution(exercise, body) = context {
  if target() == "html" {
    // Web: the solution keeps its "Solution to Exercise N" lead-in as ordinary
    // content, so the cross-document reference to the exercise still resolves.
    html.elem("div", attrs: (class: "env-solution", "data-kind": "solution"))[
      *Solution to #ref(exercise).* #body
    ]
  } else {
    block(
      width: 100%,
      inset: (left: 1em),
      above: 0.8em,
      below: 0.9em,
    )[
      *Solution to #ref(exercise).* #body
    ]
  }
}

// A small caption identifying the Lean source of a snippet. It is a caption, so
// it sits close to the code it names, but far enough that the two lines do not
// read as one paragraph: `below` sets that gap, `above` separates the caption
// from the prose that introduces the snippet.
#let lean-source(path, region) = context {
  if target() == "html" {
    // Web: the caption is a semantic div carrying the source coordinates, which
    // the site builder resolves against build/lean-index/ (module, status, and the
    // declaration the region holds).
    html.elem(
      "div",
      attrs: (
        class: "lean-source-caption",
        "data-lean-path": path,
        "data-lean-region": region,
      ),
    )[
      Lean #("\u{00B7}") #raw(path) #("\u{00B7}") #raw(region)
    ]
  } else {
    block(
      above: 1em,
      below: 0.6em,
    )[
      #set text(size: if states.is-mobile.get() or states.is-ipad.get() { 8pt } else { 8.5pt }, fill: luma(95))
      Lean #("\u{00B7}") #raw(path) #("\u{00B7}") #raw(region)
    ]
  }
}

// -- Web documents -----------------------------------------------------------
// One bundle document is one web page. There is no page geometry, no running
// head and no print typography: `web-book` installs only the rules that shape
// content, so the exported HTML is a semantic fragment the site builder can
// post-process. The print path is untouched --- `main.typ` and every standalone
// Part entrypoint still go through `_setup`.

// A block of code in the web edition: a <pre><code class="language-..."> pair with
// the source text verbatim. The print code engine (line numbers, language tab,
// tinted grid) is layout-only and is not installed for web pages; the language
// class is what a client-side highlighter keys on.
#let web-code-block(it) = {
  let language = it.lang
  let text = it.text.trim("\n", at: end, repeat: false)
  html.elem("pre")[
    #if language == none {
      html.elem("code")[#text]
    } else {
      html.elem("code", attrs: (class: "language-" + language))[#text]
    }
  ]
}

// The kinds `make-frame` numbers, i.e. every figure that becomes a semantic
// environment section rather than a caption-and-body figure.
#let _env-kinds = (
  "definition",
  "theorem",
  "proposition",
  "lemma",
  "corollary",
  "example",
  "exercise",
  "remark",
  "key-idea",
  "reference-note",
  "prerequisites",
  "recall",
)

// The web setup, analogous to `_setup` but semantic. Apply it at the top of each
// bundle document with `#show: web-book`.
#let web-book(body) = {
  // Numbering and references are shared with print: chapters print "3" and
  // sections "3.1", refs take their target's supplement ("Chapter 3", "Theorem
  // 12"), and equations stay unnumbered. The counters are bundle-global, so the
  // sequence continues across documents just as it does across print pages.
  set heading(numbering: "1.1")
  set math.equation(numbering: none)
  set ref(supplement: auto)
  show heading.where(level: 1): set heading(supplement: "Chapter")
  show heading.where(level: 2): set heading(supplement: "Section")

  // Overline, underline and cancel are painted as strokes in print. The MathML
  // exporter has no representation for those strokes --- it ignores MathKind::Line
  // and MathKind::Cancel --- but it does export accents (`<mover>`, `<munder>`), so
  // the web edition rewrites the three marks as accents carrying the line that
  // draws the same mark. The overline is U+0305, the combining overline that
  // MathML Core pairs with U+203E OVERLINE and that math fonts provide horizontal
  // variants for (`math.accent` normalizes U+203E to it); U+0332 is the combining
  // low line, the equivalent of U+005F, and U+0338 the combining long solidus
  // overlay.
  show math.overline: it => math.accent(it.body, "\u{0305}")
  show math.underline: it => math.accent(it.body, "\u{0332}")
  show math.cancel: it => math.accent(it.body, "\u{0338}")

  // Code blocks.
  show raw.where(block: true): web-code-block

  // Figures that are not numbered environments --- cetz canvases, lilaq plot
  // grids, captioned images --- hold laid-out graphics. HTML export has no
  // representation for grid or canvas layout and drops the body, so the body is
  // laid out into an inline SVG instead; the caption stays semantic HTML and the
  // label stays on the figure, so @ref keeps working.
  //
  // Environment figures are passed through untouched here; their own show rule
  // (installed below, one per kind) turns them into a section.
  show figure: it => {
    if type(it.kind) == str and it.kind in _env-kinds {
      it
    } else {
      // A labeled non-environment figure (a plot, a caption-and-body diagram)
      // carries its label the same way the environment sections do: print only
      // needs the anchor when something references it, the web edition always
      // does.
      let label = it.at("label", default: none)
      let label-str = if label == none { "" } else { str(label) }
      html.elem(
        "figure",
        attrs: (: ..if label-str != "" { (id: label-str, "data-label": label-str) } else { (:) }),
      )[
        #html.frame(it.body)
        #if it.caption != none [
          #html.elem("figcaption")[#it.caption.body]
        ]
      ]
    }
  }

  // Numbered environments and commentary. Every `_show-*` rule is target-aware:
  // in the web edition it emits the semantic environment section while keeping
  // the figure as the label target, so @ref resolves across documents.
  show: _show-definition
  show: _show-theorem
  show: _show-proposition
  show: _show-lemma
  show: _show-corollary
  show: _show-example
  show: _show-exercise
  show: _show-remark
  show: _show-key-idea
  show: _show-reference-note
  show: _show-prerequisites
  show: _show-recall

  body
}

// -- Entry points ------------------------------------------------------------
// The standalone Part entry point: one title page, then the Part's own front
// matter and contents, then its numbered material.
#let math-notes(
  title: "Mathematics Notes",
  subtitle: none,
  author: none,
  part: part-title,
  target: auto,
  mobile: auto,
  ipad: auto,
  paper: auto,
  body,
) = _setup(
  title,
  subtitle,
  author,
  "Mathematics Notes",
  part,
  target: target,
  mobile: mobile,
  ipad: ipad,
  paper: paper,
  body,
)

// The complete-book entry point: one title page for the whole book, then the
// caller's body (one global contents and the sixteen Parts).
#let book-main(
  title: "Mathematics Notes",
  subtitle: none,
  author: none,
  target: auto,
  mobile: auto,
  ipad: auto,
  paper: auto,
  body,
) = _setup(
  title,
  subtitle,
  author,
  none,
  "Personal Study Edition",
  target: target,
  mobile: mobile,
  ipad: ipad,
  paper: paper,
  body,
)

// Table of contents. The engine supplies the outline entry style (dot leaders,
// numbered entries, bold top tier) and the outline title. The depth is the only
// project choice: the complete book lists Parts and chapters, a standalone Part
// build also lists its sections. The title is shortened to "Contents" so that
// it matches the book's own heading vocabulary.
#let toc(depth: 2) = {
  // The localization override is an update in plain markup, not inside a
  // `context`. Updating the state from a context and then reading it later in a
  // page-scoped context (the Part page does) is not a fixed point in one pass:
  // the reader only sees the override after the contents has been laid out
  // again. Measured on a one-page probe, that combination costs two extra
  // layout passes; with this markup update it converges immediately.
  states.localization.update(old => old + (toc: [Contents]))
  set outline(depth: depth)
  tableofcontents
  pagebreak()
}

// Selected Solutions. Each Part's answers follow the material they answer: the
// Core answers follow the last Core chapter and the Extended answers follow the
// last Extended note. They are answers, not another chapter of the sequence, so
// the heading is unnumbered: it takes no chapter number in print, on the web, or
// in the contents, and the Part's chapter count stays the number of chapters.
#let solutions-chapter() = heading(level: 1, numbering: none)[Selected Solutions]

// Sections inside a solutions chapter stay unnumbered, so that the solutions
// keep the exercise numbers they answer.
#let appendix-section(title) = heading(level: 2, numbering: none, title)

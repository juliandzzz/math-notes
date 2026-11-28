# Diagrams — design and progress

Every commutative diagram in the book is a LaTeX `tikz-cd` document. This file
records how they are stored, how the typed sources under `notes/` place them, and
what the one-time conversion from the previous engine did — so that a later
change does not have to re-derive any of it.

Status: **working**. 71 diagram sources (69 commutative diagrams plus the two
Hall figures) under `tex/`, compiled by `just diagrams` into `build/diagram/` as
a dependency of `just book`. Every call site in `notes/parts` uses `dgm-img`, and
no `.typ` under `notes/` mentions the retired DSL.

---

## 1. Why diagrams are LaTeX and not Typst

The book previously drew its diagrams in Typst: first with `@preview/fletcher`
(pinned to `cetz 0.3.4`), then with a hand-written cetz engine in this directory.
Both were retired, for two independent reasons.

**Cost.** Measured with `typst --timings` (1.9 GB trace, 8,000,775 spans, self
time attributed per source file):

| Package | self time | share |
| --- | --- | --- |
| Typst core / unknown | 5.16 s | 43.2% |
| cetz 0.3.4 (pinned by fletcher) | 2.86 s | 23.9% |
| project sources | 1.25 s | 10.5% |
| frames (vendored theorion) | 0.93 s | 7.8% |
| zebraw | 0.58 s | 4.8% |
| fletcher | 0.42 s | 3.5% |
| cetz 0.5.3 | 0.32 s | 2.7% |
| lilaq | 0.20 s | 1.7% |
| theorion | 0.14 s | 1.2% |

Fletcher plus its pinned cetz was 3.28 s of 11.9 s CPU — 27.5%, the single
largest removable cost. The hand-written engine removed most of it, but it still
had to reimplement, in Typst, what a mature TikZ package already does: node
measurement, arrow trimming against each node's ink, bent-arrow geometry,
self-loop arcs, arrowhead sizing, label placement.

**Typographic quality.** The deeper problem was that the Typst engines placed
nodes at `coordinate * spacing` and trimmed every arrow against measured ink.
That is the right model for a diagram whose coordinates are the author's, and the
wrong one for a commutative diagram, whose geometry is an artefact of how wide the
labels happen to be: a node reading `U(op("Free") X)` pushed its column apart from
its neighbours, the same source needed a hand-tuned `spacing` per figure, and
Diagram 1 of Part I (the syntactic hierarchy) came out visibly squished. tikz-cd
derives the grid from the cells and spaces rows and columns by fixed
separations, which is what makes the figures consistent with one another.

LaTeX is a build-time dependency of the build, not of the source tree: the PDFs
are generated into `build/diagram/` by the `diagrams` recipe, which `just book`
and every `partN` depend on. So building the book does invoke TeX, but only for
figures that are missing or older than their source, and never at the cost of
committing binaries.

## 2. Layout of this directory

| Path | Contents |
| --- | --- |
| `tex/<name>.tex` | one standalone `tikz-cd` document per diagram — the source of truth |
| `DESIGN.md` | this file |

The compiled PDFs are **build output**, not tracked files: `just diagrams` writes
them to `build/diagram/<name>.pdf`, which is inside the ignored `build/` tree
alongside the book itself. Nothing under `notes/` is generated.

`<name>` is derived from the call site: the source path with `/` replaced by `-`,
the `.typ` suffix dropped, and the line the figure started on appended. So
`notes/parts/02-category-theory/core/unit03-yoneda.typ:323` becomes
`part2-core-unit03-yoneda-323`. The two Hall figures carry a descriptive suffix
instead of a line-only stem because they are panels of one figure
(`discrete-mathematics-chapters-ch02-graph-244-hall-saturating` and
`-hall-failure`).

The name is a stable identity, not a description: it does not change when the
diagram's contents change, only when the call site moves to a different line.

## 3. Preamble conventions

Commutative diagrams:

```latex
\documentclass[border=2pt,11pt]{standalone}
\usepackage{amsmath}
\usepackage{amssymb}
\usepackage{tikz-cd}
\begin{document}
\begin{tikzcd}[row sep=4em, column sep=5em]
  ...
\end{tikzcd}
\end{document}
```

- `border=2pt` makes `standalone` crop the page to the picture's bounding box
  plus 2 pt of padding, so the Typst side needs no extra margin. Measured ink
  margins across the 71 PDFs: 1.68–12.2 pt (median ≈ 5–7 pt). The 2 pt is not a
  uniform visual margin because tikz's own bounding box already includes a
  little slack around glyphs; what matters is that nothing is clipped, which was
  checked for all 71 by rasterising and confirming no ink touches the page edge.
- The matrix must not end with a row break, and must not carry a wholly empty
  first or last column. TikZ charges the full separation for a row or column even
  when every cell in it is empty, so the slack is real page area: a trailing
  row break (one extra all-empty row) cost 43.6 pt of blank height at the bottom
  of a two-row figure and 20.6-27.1 pt on the one-row ones, and an empty leading
  or trailing column cost a full `column sep` (a probe went from 95.2 pt to
  149.8 pt page width). Every one of the 69 sources had the trailing row break,
  so each figure carried one blank `row sep` band; removing it shortened the
  book from 1002 to 996 pages. Both patterns are now absent from all 69 (checked
  programmatically: no source ends with a row break, no source has a wholly
  empty first or last column). An empty cell inside a column that some other row
  uses is free and is left as written.
- `11pt` matches the book's body size (`notes/common/book/states.typ` sets
  `size: 11pt`), so diagram glyphs and matrix/operator names are the same size as
  the surrounding text.
- The separations go in the **environment's** optional argument. A
  `\tikzcdset{row sep=..., column sep=...}` in the preamble is silently ignored
  here: a probe with `column sep` 2em / 5em / 17em through `\tikzcdset` produced
  identical 65.655 pt pages, while the same three values inside
  `\begin{tikzcd}[...]` produced 43.5 / 76.3 / 207.2 pt. (This is why an early
  round of 71 compiled PDFs looked uniform: every call-site `spacing` pair had
  been dropped.)
- They are written plain, border-to-border — no `between origins` — so a call
  site's `spacing: (h, v)` maps 1:1 onto the two numbers. The default is `4em`
  rows and `5em` columns, the old `dgm` wrapper's own default vector converted.
- Font is pdfLaTeX's default Computer Modern, deliberately. The body text is New
  Computer Modern; the glyph difference is small and the user chose the simpler
  toolchain over exact font parity.

The Hall figures use plain `tikz` rather than `tikz-cd`, because a bipartite
graph is not a commuting diagram: see §5.

## 4. How `notes/common/diagrams.typ` places one

The module exports `dgm-img`:

```typst
#import "/build/diagram/index.typ": diagram-pages

#let dgm-img(name) = block(
  width: 100%,
  breakable: false,
  above: 0.9em,
  below: 1em,
  align(center, image("/build/diagram/all.pdf", page: diagram-pages.at(name))),
)
```

This is the shape the old `cd(…)` wrapper had — centred, unbreakable, with
display spacing — so a call site that read `#cd(dgm(...))` now reads
`#dgm-img("...")` and nothing else about the surrounding text changes.

Embedding pages from a single multi-page `all.pdf` indexed by `diagram-pages`
allows Typst to reuse font objects: the full-book embedded font count dropped
from 293 fonts to 31 fonts (eliminating 262 duplicate Computer Modern font
embeddings across the document), reducing the full book PDF from 26 MB to 24 MB
and Part II from 4.3 MB to 3.0 MB.

It deliberately does **not** build a `#figure`. Only one call site carried a
caption (`part1/core/core01-logical-systems.typ:124`), and it was already inside
its own `#figure(caption:, kind:, supplement:, placement:) <label>`, where
`dgm-img(...)` is now simply the body argument. Wrapping again inside the helper
would have nested figures and broken the numbering. The rule for authors is the
same: if the diagram needs a caption, label or number, wrap `dgm-img` in your own
`#figure`; the helper only supplies the box.

Glyph embedding is vector: Typst's `#image` on the generated PDF keeps the
embedded Type 1C fonts (`pdffonts` on the resulting book still lists them), so
nothing is rasterised.

## 5. Diagram-specific conventions

### 5.1 Arrows

Every arrow is emitted **inside its source cell**, addressed by tikz-cd direction
shorthands — a run of `r`/`l` and `u`/`d` matching the target cell's
displacement:

```latex
{C} \arrow[r, "{F}"] \arrow[dr, bend left=12, "{g}"] & {D} \\
{A} & {B} \arrow[ul, "{h}"] \\
```

`\arrow[to=<cell name>, ...]` does **not** work in this TeX Live: tikz-cd's
`\arrow` tests the target against `\pgf@sh@ns@<name>` and otherwise hands the
argument to its cell parser, which only accumulates direction letters and
silently drops anything else, producing `No shape named tikz@f@1-1-1 is known`.
A long diagonal therefore costs nothing extra — it is just a longer letter run
(`ddr`, `uur`, `drr`) — and no absolute or named coordinates are needed anywhere.

### 5.2 Braces around every cell and label

Every cell body and every quoted arrow label is wrapped in braces:

```latex
{[C^{op}, \operatorname{Set}]} \arrow[r, "{\mathrm{Hom}(A, h)}"] & {...}
```

Unbraced, a node whose text starts with `[` — the presheaf category
`[C^{op}, Set]` — is parsed as the environment's optional argument, and labels
such as `\mathrm{Hom}(A, h)` or `\pi_{k}` break tikz-cd's quote/key parsing.
`{...}` fixes both cases and is harmless otherwise.

### 5.3 Label side

The quote mark means "the other side". For a rightward arrow `"x"` is above and
`"x"'` below; for a downward arrow `"L"'` is left and `"R"` right. The book's
dominant choice is fletcher's `label-side: left`, which maps to the unprimed
form; `label-side: right` takes the prime.

Bent arrows are the exception. Fletcher placed a bent arrow's label on the side
the arrow **bows** (the side with room), which is the opposite of tikz-cd's
default for the same arrow. So a bent arrow is primed exactly when its bend is
negative (bows right), and otherwise follows `label-side`. Getting this wrong
makes the label overlap the stroke; it was the one systematic defect found in the
visual review of the converted figures.

`bend left`/`bend right` keep fletcher's "left of travel" sense, so a positive
degree stays `bend left` and a negative one becomes `bend right`.

### 5.4 Dashed arrows and unique existence

`darr` (asserted existence) is a dashed arrow, `dashed` in tikz-cd. `uarr`
(unique existence) is drawn as a dashed arrow labelled `\exists!`.
Self-loops are emitted in the node's own cell as:

```latex
\arrow[loop, distance=2.4em, out=120, in=60, Rightarrow, "{\eta}"]
```

`loop above, looseness=1.00` renders as a squashed, near-degenerate stroke and
`double` mangles the arc; both were rejected after probes. `out`/`in` with an
explicit `distance` produces the clean arc.

### 5.5 Typst → LaTeX label translation

Labels are Typst markup, so they had to be translated. 264 distinct math snippets
and four text labels, with these mappings:

| Typst | LaTeX |
| --- | --- |
| `op("Lan")`, `op("Set")` | `\operatorname{Lan}`, `\operatorname{Set}` |
| `upright(...)` | `\mathrm{...}` |
| `"literal"` (a bare text run in math) | `\mathrm{literal}` |
| `ZZ`, `RR`, `QQ`, `NN` | `\mathbb{Z}`, `\mathbb{R}`, `\mathbb{Q}`, `\mathbb{N}` |
| `epsilon`, `phi` | `\varepsilon`, `\varphi` |
| `compose` | `\circ` |
| `slash` | `/` |
| `times` | `\times` |
| `tack.r` | `\vdash` |
| `*bold*` (markup) | `\textbf{bold}` |
| literal Unicode (`∩`, `⊗`, `≅`, `Ω`, …) | the corresponding control sequence |

Two ordering rules matter and are easy to get wrong:

- Script arguments must be grouped **before** the word pass, so `C^op` becomes
  `C^{op}` rather than `C^{o}p`. The reverse order silently mangles every
  superscript.
- A multi-letter math word that is not in the word map is emitted verbatim as
  separate italic letters, because that is what Typst sets: it is `C^op`, not
  `C^{\mathrm{op}}`. Adding a word to the map is the only way to change that.

### 5.6 Matrix construction

The `dgm(...)` bodies were converted mechanically:

1. Collect the distinct `x` values of all nodes **and** arrow endpoints,
   ascending → columns; the distinct `y` values → rows. `y` grows **down** in the
   old DSL and matrices are written row by row top to bottom, so ascending `y` is
   row order, no negation needed.
2. Cell `(row, column)` carries that node's body plus every arrow leaving it.
   Empty cells emit nothing.
3. An endpoint that matches no node is snapped to the nearest node within
   0.35 units. Exactly one call site needed this
   (`part2/core/unit05-adjunctions.typ:492`, aiming at `(1.9, 1.2)` for the node
   at `(1.9, 1.1)`).
4. A `spacing: (h, v)` option becomes that figure's `row sep`/`column sep` in its
   `\begin{tikzcd}[...]`; absent one, the defaults of §3 apply. A label wider than
   the default cell widens that single figure's `column sep` rather than being
   shortened or wrapped (`part2-core-unit06-lean-250` went to 12em,
   `part2-extended-extB-limits-93` to 4.2em, `part2-core-unit01-categories-211`
   to 9em together with `bend left=30` so the curved label clears the straight
   arrow).

`spacing` and `label-side` are the only options the old DSL ever used, apart from
`label`, `bend` and the arrow kind.

## 6. The two Hall figures

`notes/parts/12-discrete-mathematics/chapters/ch02-graph.typ` draws a bipartite
graph with circular vertices and coloured edges, not a commuting diagram, so it is
plain `tikz`:

- vertices are `circle` nodes, `minimum size=15pt`, `inner sep=4pt`, stroke
  `black!41` at 0.75pt;
- ordinary edges are `black!27` at 0.55pt, matching edges are
  `rgb(43,128,100)` at 1.1pt;
- in the failure panel, the `A` side is filled `rgb(220,236,246)` with stroke
  `rgb(57,123,154)`, and `b_1`/`b_2` are filled `rgb(250,231,213)` with stroke
  `rgb(193,123,50)`;
- positions sit on a 2.0 cm × 1.0 cm grid with the source's `y` axis negated, so
  `a_1` is at the top.

Both panels are placed in the same `#figure(grid(columns: 2, ...))` that the old
version used, through `#image("/build/diagram/<name>.pdf")` rather
than `dgm-img`, because each panel already sits inside an `align(center)` with
its own bold 9pt mini-caption. The shared caption, `kind: "diagram"`,
`supplement: [Diagram]`, `placement: none` and the label
`<dm-g-hall-visualization>` are unchanged.

The first attempt drew both panels bottom-up and let the circles touch; the
negated `y` axis and the 2.0 cm horizontal grid fixed it.

## 7. Regenerating

```sh
just diagrams     # explicit; also runs automatically as a dependency of `book`
                  # and of every `partN`
```

is executed by `notes/common/diagram/build.py`:

- **Dependency, not a manual step.** `book` and each `partN` depend on
  `diagrams`, so `just book` compiles whatever is stale before Typst runs.
  Compiling a diagram by hand is never necessary, and a fresh checkout needs no
  committed binaries.
- **Incremental.** Recompilation only triggers when `build/diagram/all.pdf` or
  `index.typ` is missing or older than any `tex/<name>.tex`. When up to date,
  it returns immediately in ~0.03 s.
- **Single-process multi-page compile.** All 71 diagrams are combined into
  `all.tex` under `\documentclass[multi={tikzcd,tikzpicture},border=2pt,11pt]{standalone}`
  and compiled in a single `pdflatex` invocation in **~2.3 s** (down from 23.5 s CPU
  across multiple parallel processes), generating `build/diagram/all.pdf` and
  `build/diagram/index.typ`.
- **Zero external Python dependencies.** The build script uses only Python standard
  library modules (`glob`, `os`, `sys`, `time`); no PyMuPDF or third-party packages needed.
- **Fails loudly.** `pdflatex -halt-on-error` plus log parsing stops on the first
  broken figure and outputs the `! …` error block.

The one-time conversion was done by two Node scripts (a Typst-markup → LaTeX
translator and a `dgm(...)` → tikzcd-matrix generator). They ran against a
`dgm(...)` DSL that no longer exists in the tree, so they are scratch, not
committed: the `.tex` files are the source of truth now, and §4–§6 record every
rule they encoded in case a figure has to be rebuilt by hand.

## 8. Verification

- 69 of 69 commutative diagrams generated and 69 of 69 compiled by `pdflatex`
  with zero errors; the two Hall panels compiled separately.
- One call-site defect was found *after* the diagrams themselves were correct:
  the rewrite pass that replaced `#cd(dgm(...))` with `dgm-img("…")` looked the
  block up with `src.find('cd(dgm(', line - 1)`, passing the block's **line
  number** where a character offset was expected, and it walked the blocks in
  reverse line order. Every file with more than one diagram therefore got its
  diagram names assigned in **reverse document order**, so e.g. the triangle on
  p. 76 read `X ⇒ A → B` while its text described `A → B → C`. The `.tex` corpus
  was never affected (its names come from the extractor's real line numbers, see
  the manifest check below). Fixed by remapping each call site to the stem whose
  suffix is the original block line, in document order; verified by comparing the
  label set of every original `dgm(...)` block against its assigned `.tex`, and
  by arrow counts (69/69 agree, counting `edge(...)` self-loops as arrows).
- Visual review of all 69 found two systematic defects, both fixed: bent-arrow
  labels on the wrong side (functors-355, extA-foundations-85, limits-211,
  categories-211, extB-limits-93 all read as overlapping strokes), and the
  bottom-up Hall panels.
- After the `row sep`/`column sep` fix (§3) every figure was recompiled and
  re-inspected as a rendered PNG in labelled contact sheets. Remaining cosmetic
  residue: in the three-parallel-arrow diamonds (notably
  `part2-extended-extA-foundations-85`, three functors `C ⇒ D`) the three
  arrowheads converge on the same corner and their tips crowd slightly; it is
  legible and was left as is.
- Full-book confirmation after cropping: `just book` exits 0 with empty stderr,
  996 A4 pages, ~7.6 s wall, 27.6 MB. Standalone Parts: I 256, II 123, III 161,
  discrete-mathematics 80. Spot-checked in place: the syntactic hierarchy (Part I,
  Diagram 1, p. 14), the triangle on p. 76, the category-of-elements square on
  p. 824 and both Hall panels (p. 414) render correctly inside their figures, and
  no glyph is clipped at any diagram's page edge (all 71 checked by rasterising).
- Typst embeds the PDFs as vector content: `pdffonts` on the book lists both the
  body's NewCM CID faces and the diagrams' embedded Type 1 CM faces.

## 9. Scratch / cleanup

The retired cetz engine (`lib.typ`, `layout.typ`, `draw.typ`, `stroke.typ`) has
been deleted along with `cd`, `dgm`, `obj`, `arr`, `darr`, `uarr`, `node`, `edge`
and `diagram` from `notes/common/diagrams.typ`. The conversion scratch material
under `/tmp/dg`, `/tmp/dg2`, `/tmp/dg3` and the probe directory `.pb/` are not
part of the tree and can be removed.

The committed `pdf/` directory has been deleted: its 2.5 MB of PDFs are now
regenerated into `build/diagram/` by the `diagrams` recipe (§7), which sits under
the already-ignored `build/` tree. A `git checkout` that predates this change
still sees them as tracked files, so the migration is `git rm -r
notes/common/diagram/pdf`; nothing under `notes/` is build output.

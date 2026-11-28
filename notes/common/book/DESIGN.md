# Book engine — design and progress

Hand-written book engine that replaces `@preview/bookly:5.2.0` for this project.
Read this file first: it records the design decisions and the current progress, so
no one needs to re-derive them from the package sources or from the build traces.

Status: **done**. `template.typ` imports `notes/common/book/lib.typ`; bookly and
equate are no longer dependencies.

Guiding rule set by the owner: **typographic quality decides, not parity with
bookly.** Where bookly's behaviour makes the book worse, the engine does the
better thing and the deviation is recorded here.

---

## 1. Why own the engine

Measured CPU budget of the pre-optimization full book (110.6 s CPU / 3.48 GB
`--timings` trace): Typst core 38.9 s, fletcher+cetz 24.0 s, theorion 20.2 s,
**equate 7.4 s**, zebraw 6.2 s, **bookly 3.3 s**, lilaq 3.2 s. Bookly's own hot
spot was `bookly.typ:122` (2.149 s, 98 654 calls) — the per-paragraph `<eq-end>`
query. Equate (7.4 s) was only there because bookly installed
`show: equate.with(breakable: true, sub-numbering: true)` at `bookly.typ:65`.

Bookly could not be neutralized from outside: a selector-less show rule installed
in an outer scope runs *before* any inner show rule, so `show math.equation: it
=> it` in the template never prevents equate from running (proved with a probe:
`it => [#it.body]` raised "maximum show rule depth exceeded"). Owning the engine
is the only way to remove that work.

### 1.1 Post-optimization budget (for the next round of work)

Fresh `--timings` trace of the book (8.0 s wall, 3 passes, 10.8 M spans,
1.3 GB dump; parsed with a streaming B/E pairer, never `JSON.parse` on the file):

| Where | Self ms | Note |
| --- | ---: | --- |
| `func call` (total, all files) | 11 257 | 2.08 M calls — the interpreter itself |
| `layout document` | 5 389 | 3 passes ≈ 1.8 s each |
| `realize` | 4 732 | 538 k calls, style/show-rule resolution |
| `prepare` + `finalize` | 4 958 | per-block framing |
| `linebreak_optimized*` | 4 489 | 100 k attempts |
| zebraw (`src/mod.typ`) | 2 587 | **largest single package now** |
| cetz `draw/shapes.typ` | 1 318 | diagram drawing |
| zebraw `src/util.typ` | 1 250 | syntax highlighting |
| `frames/indent.typ` | 1 150 | theorion indent repair |
| cetz `canvas.typ` | 1 049 | one canvas per diagram |
| `frames/frame.typ` | 972 | frame setup |
| lilaq axis+diagram | 952 | plots |
| `frames/display.typ` | 809 | 2 864 frames × metadata query |

So the packages the objective named are no longer the cost. What is left, in
order: Typst's own interpreter and layout (irreducible without changing the
document), zebraw (~3.9 s including util), cetz's drawing (unavoidable — it is a
drawing library), and two vendored theorion behaviours that could still go:
`display.typ` costs 809 ms because each frame looks up "the first
`<theorion-frame-metadata>` after this figure" by query; `indent.typ` costs
1 150 ms for indentation the book does not use. Both are safe to remove if a
further speed-up is wanted, worth roughly 2 s of the 8 s.

## 2. What the book actually uses from bookly

Only: `bookly`, `classic` (theme function + Part page), `default-colors`,
`states`, `reset-counters`, `tableofcontents`, `main-matter`.

Never used anywhere in `notes/`: Tufte layout, marginalia, `showybox` custom
boxes, `subpar`/`subfigure`, `suboutline`/minitoc, `hydra` running heads,
appendix, list of figures/tables, `short-or-long`, `partial-outline`,
`book-title-page`, `thesis-title-page`, `back-cover`, `boxeq`, `noindent`,
`<nonum-sec>`, `<nonum-eq>`, `<bookly-title>` metadata, citations, the JSON i18n
resources (English only).

## 3. What is dropped, and why

| Dropped | Reason |
| --- | --- |
| `equate` and `show: equate.with(breakable: true, …)` | 7.4 s CPU, **and it made the typography worse** — see §4.1. |
| `show par` `<eq-end>` workaround (`bookly.typ:118-147`) | 98 654 queries / 2.15 s to suppress a first-line indent the book does not have. |
| The `<eq-end>`/`<eq-parbreak>` decoration after every block equation | It exists only to feed the query above. Measured: output is byte-identical without it (both variants give `pdftotext` md5 `5c244ddb…` on Part I). Pure dead weight. |
| `numbering-eq` closure + `set math.equation(numbering: …)` | The book prints no equation numbers; a bare `numbering: none` skips a state read per display equation. |
| `hydra` running head | Two `context` spans per page resolving a heading query and a live counter display; the book prints no running head. |
| JSON i18n (`json("resources/i18n/en.json")`) | One language; a dictionary does the same with no file read. |
| Tufte / marginalia / showybox / subpar / suboutline | Never enabled; each carries layout-coupled state. |
| `page-numbering` state and the `"1/1"` pattern | Classic's footer prints `counter(page).display()`, so the pattern is never applied. The footer prints the bare counter. |
| Title-page / back-cover / thesis helpers | The book has its own cover (`_cover` in `template.typ`). |
| `open-right`, `alt-margins`, `part-numbering`, `justify-headings`, `paper-size` states | Constant per document; they are plain arguments to `book(…)` now, so no state read and no per-page context. |

## 4. Deliberate deviations from bookly

### 4.1 Display equations are no longer broken across pages

Equate's one visible effect on this book was page breaking inside display
equations. It is wrong typography:

- A chain of equational steps (`t → t₁ → … → tₙ`) is split across a page break,
  leaving orphaned step fragments at the foot of one page and their continuation
  at the head of the next (Parts I p. 41-42).
- A grammar production `φ ::= P` is left alone at the bottom of a page while its
  remaining alternatives start the next page (Parts I p. 81-82).

Without equate, native Typst 0.15.1 keeps a tall display equation whole and moves
the block to the next page — a reduction chain stays in one piece and its prose
follows it. Verified by rendering both variants of both pages.

Equations are unnumbered (`template.typ` sets `numbering: none`) and never
cross-referenced (1 `<eq-…>` label, 0 `@eq-` refs), so nothing relied on equate.
Typst 0.15.1 also aligns `&` in display math and scales delimiters natively.

### 4.2 Cost of the deviation

Part I: 5.1 s → 4.3 s. Full book: 13.5 s → 11.2 s. Page count unchanged (999),
zero warnings.

### 4.3 Paragraph and display rhythm

`lib.typ` installs the paragraph rule at book scope. Device editions use a
slightly tighter lead; all editions use restrained word/letter spacing and a
small first-line indent to separate paragraphs without opening large gaps.
Display spacing is set on block equations only. Headings, table cells, and
cover blocks stay ragged where justification would make gaps.

### 4.4 The phone edition is the iPad edition with the phone's page shape

Print is A4; the two device editions carry their device's page shape so that a
page filled on the device leaves no letterbox:

| Edition | Page | Ratio | Side margin | Measure | Type |
| --- | --- | --- | --- | --- | --- |
| print | 210 × 297 mm (A4) | 1:√2 | 25 mm | 453.5 pt | 11 pt |
| iPad 10.9" | 158 × 227 mm | 1640:2360 (0.696) | 6 mm | 413.9 pt | 11.5 pt |
| iPhone 14 Pro | 158 × 293.49 mm | 393:730 (0.538) | 4 mm | 425.2 pt | 11.5 pt |

The phone edition deliberately reuses the iPad's width and typography.
A 65mm-wide phone page was too narrow to read: its measure was 17 em, against
36 em on iPad and 41 em in print, so prose hyphenated constantly and display
formulas had to be broken in places the other editions set on one line. At 158mm
the phone keeps the iPad's comfortable line length, and its display breaks are the
iPad's apart from the pages where the 3% wider measure lets a formula fit on one
line. Only the page *height* is the phone's.

The phone page then takes *tighter* side margins than the iPad (4mm against 6mm,
and 6mm against 8mm vertically). The screen is the whole medium here, so the
2mm saved per side is worth about 3% more characters per line at no cost in
display breaks, and it still leaves roughly 10pt of clear screen per side once
the page is scaled to fill a 393pt-wide device — about two thirds of the ~16pt
an interactive iOS layout would use, which is as tight as a text page should go.
Because the phone page no longer shares the iPad's measure, its display breaks
are not identical to the iPad's; `layout_audit.py` is run per edition for that
reason.

The iPad's 0.696 is deliberately not the nominal 4:3 (0.750): the 10.9" panel is
1640 × 2360, and 158 × 227 mm tracks that to within 0.1%, whereas a true 4:3 page
would be 158 × 210.7 mm and leave a visible band on the device. The phone height
is written as a ratio (`158mm * 730 / 393`) rather than a rounded millimetre
value, so the ratio is exact and a width change keeps it.

The phone height is set by the Dynamic Island, and *not* by subtracting both
insets from the screen. A reader scales the page to the screen width and then
centres it vertically, so the leftover from 852pt is split equally between top
and bottom; the page clears the island only if *half* the leftover is at least
the 59pt island inset. That requires a page of 852 − 2×59 = 734pt or less.
The page is set to 730pt (= 158mm × 730 / 393), which leaves 61pt above and
below: 2pt of clearance under the island to absorb rounding and antialiasing,
and 27pt of spare room above the 34pt home indicator.

A page of 852 − 59 − 34 = 759pt, the obvious arithmetic, is still 25pt too
tall: it leaves 46.5pt at the top once centred, and the island overlaps it by
12.5pt. This is why the first attempt visibly touched the island.

Because the phone page is the iPad page, nothing else branches on `is-mobile`
for presentation: type size, par settings, heading metrics, table sizing, the
cover and the Part page all treat `is-m or is-pad` alike. The old 65mm-era
workarounds — 10pt body text, 7pt tables, a stacked single-column fallback for
`comparison-table` — were removed rather than kept behind a dead condition.

Both places that set the page must agree: `page-rules` in `page.typ` for the
body, and `_cover` in `template.typ` for the cover, which prints before the
theme is installed and therefore sets its own geometry.

## 5. Behaviour that must be preserved exactly

These are the invariants whose loss would silently change the printed book. All
are verified against the recorded baselines.

1. **Page numbering.** The footer prints `counter(page).display()`; the visible
   number is plain `1, 2, 3…`.
2. **Flowing body.** Level-1 headings never break the page. Only `part-page`,
   `division` and `part-banner` break explicitly.
3. **Level-1 banner.** `v(4em)` / 1.5 em "<Kind> <n>" / blank line / 2 em title /
   `v(3em)` for a numbered heading; `v(1em)` / 2 em title / `v(2em)` for an
   unnumbered one. Kind comes from `head.supplement`, defaulting to "Chapter".
4. **Counters reset** at each level-1 heading: equation, image figures, table
   figures, footnote.
5. **Figure numbering** — `num-pattern-fig` (`"1.1"`) applied to
   `(counter(heading).first(), n)`, for `figure.where(kind: image)` and
   `figure.where(kind: table)` **only**. A figure of another kind (e.g.
   `kind: "diagram"` with an explicit supplement) keeps its own numbering: one
   auto-kind figure in part 4 prints "Figure 1.1" while chapter `kind: "diagram"`
   figures print "Diagram 1".
6. **Caption separator** `[ -- ]`; tables' captions on top; image `gap: 1.5em`.
7. **Contents styling.** Dot leaders (`outline.entry(fill: box(width: 1fr,
   repeat(gap: 0.25em)[.]))`), `1em`/`2em` hanging indents, `outline(depth: 3)`
   default (the template sets depth 1 or 2), title from
   `states.localization.toc`, bookmarked so PDF readers can jump back to it.
   `<book-part>` entries (Part pages, Extended-half Part banners) are bold; a
   level-1 entry after a `<book-part>` heading is indented `1em` in the text
   weight; any other level-1 entry (preface, standalone chapters) is bold with
   `v(0.5em)` above.
8. **Contents localization.** `template.typ`'s `toc()` does a *plain markup*
   `states.localization.update(...)` — not inside a `context`. Doing it inside a
   `context` costs two extra layout passes.
9. **Part page.** Centred Part line over the Part title, static Roman number
   supplied by the caller, hidden heading `<book-part>` carrying the contents
   entry "Part N — Title".
10. **Proof.** `template.typ` uses the same `statement-lead` rule as numbered
    environments to keep a list- or display-led label with its content. No QED state.
11. **Text setup.** `lib.typ` owns body justification, paragraph indent, and
    display spacing. Raw Lean keeps literal glyphs (`ligatures: false`).

## 6. Module map (`notes/common/book/`)

Split by function, one concern per file:

| File | Contents |
| --- | --- |
| `states.typ` | the states the book reads, `default-colors`, `default-fonts` |
| `localization.typ` | English vocabulary dictionary |
| `page.typ` | `page-footer`, `page-rules` (paper, footnote rule) |
| `headings.typ` | `reset-counters`, `heading-rules` (level 1/2/3) |
| `figures.typ` | `fig-supplement`, `figure-rules` |
| `outline.typ` | `outline-entry`, `outline-rules`, `tableofcontents` |
| `theme.typ` | `theme` — installs page/heading/figure/outline in one scope |
| `lib.typ` | `book(…)`, `main-matter`, `front-matter`; re-exports the public API |

Public API imported by `template.typ`: `book`, `default-colors`, `states`,
`tableofcontents`, `main-matter`, `reset-counters`.

## 7. Verification protocol

Feedback loop is one Part, never the full book:

- Part I: `just part1` → **256 pages**.
- Part IV: `just part4` → **161 pages**.
- Part II (diagram-heavy): `just part2` → **123 pages**.
- Part XII (Hall figures): `just discrete-mathematics` → **80 pages**.
- Full book: `just book` → **1172 pages, ~7.6 s, 3 layout passes, zero
  warnings**.
- Hard rules: no Lean source edits, no maths edits, nothing committed.

These counts are from the current tree, after diagrams moved to `tikz-cd` PDFs
(see `notes/common/diagram/DESIGN.md`). They match the recorded pre-migration
baseline, with one caveat: the first version of the diagram PDFs carried a blank
trailing matrix row that made the book 1002 pages; cropping that row returned it
to 996.

## 8. Progress log

- [x] Read bookly 5.2.0, map what is used.
- [x] Baseline hashes recorded (Part I, Part IV).
- [x] Vendored modules: states, localization, page, headings, tables, figures,
      outline, theme, lib.
- [x] `template.typ` rewritten to import the vendored engine.
- [x] Verified Part I (255 p) and Part IV (162 p, identical).
- [x] Dropped equate; deviation checked by rendering the affected pages.
- [x] Full book: 3 passes, zero warnings (page count and time as in §7).
- [x] Delete scratch artifacts (`.probe/`, `/tmp` traces and prof scripts).

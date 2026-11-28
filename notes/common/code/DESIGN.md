# Vendored Code Block Engine

## 1. Context and Problem

Code blocks throughout the book display Lean formalizations (extracted from `lean/` via `lean-snippet`) and occasional syntax snippets. The project previously rendered block code through `@preview/zebraw:0.6.3`.

Profile analysis of the full book via DuckDB on `t_book.json` revealed that `zebraw` was the **single largest third-party package bottleneck** in the book:
- **5.76 s** CPU self-time attributed to `zebraw` (`mod.typ` 3.49 s, `util.typ` 1.69 s, `indentation.typ` 0.58 s).
- **8,213** `layout_grid` invocations with 6.71 s inclusive time.
- **74,853** internal function calls in `mod.typ`.

### Root Causes in Upstream `zebraw`

1. **$O(N)$ `measure()` layout loop**:
   For every code block, `zebraw` wrapped rendering in `context layout(code-block-size => ...)`. Inside this callback, it mapped over every single line of code and called:
   ```typst
   measure(g(render-line(last-line), render-line(line)), width: code-block-size.width).height
   ```
   This triggered tens of thousands of speculative layout passes across the book just to precompute line heights.
2. **Three-layer nested grids**:
   Instead of using a single two-column grid, `zebraw` rendered the entire line-number column in one subgrid, the entire code column in a second subgrid, and wrapped both in an outer parent grid. It needed the manual line height measurement above only because two independent grids cannot otherwise synchronize row heights during line wrapping.
3. **`measure()` in line indentation**:
   `indentation.typ` invoked `let line-height = measure("|").height` on every single rendered line.
4. **Language tab negative-space hack**:
   The language tab was positioned with `context { v(-measure(lang-tab).height); h(1fr); lang-tab }`, adding another layout measurement and negative vertical offset.

---

## 2. Actual Requirements of the Project

Audit of the book sources and `notes/common/template.typ` showed that the book utilizes only 4 capabilities:
- **Line numbering**: Right-aligned, monospace line numbers on the left.
- **Language badge**: Light teal/mint badge (`#effbf9`) on the top-right border indicating `lean` or language name.
- **Background and radius**: Light gray tint (`luma(247)`) with `0.2em` corner radius.
- **Natural breakability**: Seamless cross-page breaking when code spans page boundaries.

None of the following upstream features were ever used in the book:
- Comments / callout annotations (`comment-flag`, `comments`)
- Alternating zebra stripes (the book uses a uniform single background)
- Indentation vertical guide lines
- HTML clipboard scripts / CSS exports
- Dynamic state / theme switching

---

## 3. Architecture of `notes/common/code/`

The engine is split cleanly into single-responsibility modules:

- **`tab.typ`**:
  Positions the language tab on the top-right border using `place(top + right, dy: -1.48em, box(...))`.
  - Zero `measure()` calls.
  - Zero `context` blocks.
  - Uses `outset: (bottom: radius)` so the tab seamlessly merges into the block background.

- **`render.typ`**:
  Constructs a single-layer, two-column Typst `grid(columns: (num-width, 1fr), ...)`:
  - Column 0: Line numbers, right-aligned, wrapped in `pdf.artifact(...)` so copying code from PDF does not copy line numbers. Width is `2.1em` for $< 100$ lines, expanding automatically for larger files.
  - Column 1: Syntax-highlighted code (`line.body`).
  - Blank lines (`line.text.trim() == ""`) are rendered as `[\ ]` to maintain line height.
  - Line wrapping is handled automatically by Typst's Rust layout engine: wrapping a line naturally expands the entire row, keeping line number and code baseline synchronized without any scripting overhead.
  - Supports optional `highlight-lines` per line.

- **`lib.typ`**:
  Public entry point `code-block`. Supports both:
  - Show rules: `show raw.where(block: true): code-block.with(...)`
  - Wrapper calls: `#code-block(highlight-lines: (2,))[ ... ]`

---

## 4. Verification and Visual Fidelity

Visual comparison against `@preview/zebraw:0.6.3` (verified via Ghostscript side-by-side renders):
- Font, text size, and syntax highlighting: identical.
- Line numbers alignment and column width: identical.
- Top-right language badge: identical pixel alignment and background color (`#effbf9`).
- Line wrapping: identical top-aligned line numbering during wrap.
- Page breaks: breakable block splits across pages cleanly.

---

## 5. Measured Performance Benchmark (DuckDB Profile)

Measured on full-book Chrome trace before and after replacement (ETL into columnar Parquet):

| Metric | Upstream `zebraw:0.6.3` | Vendored `notes/common/code/` | Improvement |
| :--- | ---: | ---: | :--- |
| **Code engine self-time** | **5.792 s** | **0.592 s** | **-89.8% (~10x faster)** |
| **`layout_grid` invocations** | **8,272 calls** | **328 calls** | **-7,944 calls (-96.0%)** |
| **Total trace spans** | 4,451,028 spans | 4,080,228 spans | -370,800 spans |
| **Total compilation self-time** | 50.08 s | 43.41 s | -6.67 s CPU time |


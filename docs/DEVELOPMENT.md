# Development & Architecture Guide

This document holds the maintainer, build-system, and Lean-integration reference that external readers do not need on the front page of `README.md`. For prose and pedagogical conventions, see [`notes/AUTHORING.md`](../notes/AUTHORING.md).

## Entrypoints and Part Composition

- **`notes/main.typ`** — canonical unified-book entrypoint (`build/math-notes.pdf`). Composes all sixteen Parts in two passes: first the Core chapters and Selected Solutions of Parts I–XVI in order, then the Extended Notes, Extended Solutions (where present), and References of each Part.
- **`notes/web.typ`** — HTML/bundle entrypoint (`build/web-raw/`) exporting one HTML document per page plus `book-structure.json` for `backend/` (`notes-builder`).
- **`notes/parts/<NN-slug>/content.typ`** — authoritative composition module for a single Part, exporting `part-info`, `frontmatter()`, `core()`, `solutions()`, `extended(part: none)`, `solutions-extended()` (when present), `references()`, and `body()`.
- **`notes/parts/<NN-slug>/main.typ`** — thin standalone wrapper (`just partN`) that applies `part-main(...)` and calls `frontmatter()` + `body()` from the same `content.typ`.
- **`notes/common/`** — shared Typst infrastructure: `template.typ` (page geometry, headings, numbered environments), `bibliography.typ`, `lean.typ` (`lean-snippet`/`lean-source`), `references.typ` (`part-ref`/`note-ref`), `diagrams.typ` + `diagram/tex/*.tex` (compiled to `build/diagram/` via `notes/common/diagram/build.py`), `tables.typ`, and `tools/` (layout & math linters).

## Mobile, iPad, and Tagged PDF Builds

- **`just book-mobile` / `just parts-mobile`**: phone-proportioned edition (`158mm` width, `11.5pt` body, height scaled to clear mobile reader chrome).
- **`just book-ipad` / `just parts-ipad`**: iPad-proportioned edition (`158mm` width, `11.5pt` body, `4:3`-friendly height).
- **PDF tagging**: `justfile` sets `pdf-flags := "--no-pdf-tags"` by default to keep PDF size compact; override per run with `just pdf-flags="" book` when a tagged accessible PDF is required.

## Lean 4 Integration

### Snippet Inclusion in Typst

Lean regions are delimited by `-- BEGIN: <name>` and `-- END: <name>` comments and embedded verbatim at Typst compile time (resolved from `--root .`):

```typst
#lean-source("/lean/Foundations/LogicAndProof.lean", "impl_trans")
#lean-snippet("/lean/Foundations/LogicAndProof.lean", "impl_trans")
```

Missing, duplicate, or misordered markers are compile-time errors.

### Compiling & Checking Modules

```sh
lake build Foundations.ProofSystems     # single module
lake build Foundations                  # one Part library
lake -q build                           # all 16 libraries + WebMeta + Tools
grep -RnwE --include='*.lean' --exclude-dir=Tools 'sorry|admit' lean/
```

Every companion file begins with the Lean 4 `module` header, imports `Mathlib` and `public meta import WebMeta`, opens `@[expose] public section`, and uses its module path as its namespace. Declarations linked to book theorems carry `@[book_ref "<typst-label>"]`.

### Blueprint & Proof Browser Extraction

- `just lean-blueprint` writes `build/blueprint-refs.json` from compiled Lean artifacts; `just blueprint` joins them with `build/web-raw` into `build/blueprint/`.
- `just lean-extract` assembles `build/lean-index/` from Lake proof-capture artifacts under `.lake/build/proof-browser/` without re-elaborating proofs; `just web-data` combines `web-raw`, SVG diagrams, `lean-index`, and build-time MathJax into `build/web-data/`.
- If a single module's proof-browser capture is missing after a cache restore, move its `.trace` aside under `.lake/build/lib/lean/`, run `LAKE_ARTIFACT_CACHE=false lake --no-cache build +Part.Module`, and re-run `just lean-extract`.

### Local Lean Library Reuse (`lakefile.toml`)

`lakefile.toml` declares local path dependencies beside this repository (`../lean/mathlib4`, `../lean/cslib`, `../lean/FLT`, `../lean/jordan_pick`, `../lean/Foundation`, `../lean/kolmogorov_extension4`, `../lean/brownian-motion`, `../lean/formal-mathfin`) pinned to the shared `lean-toolchain`. Lake reads their prebuilt `.olean` artifacts directly without modifying those checkouts.

## Adding a New Numbered Part

1. Create `notes/parts/<NN-slug>/` with `main.typ`, `content.typ`, `frontmatter/`, `core/`, `extended/`, and `references.typ` (strictly 7-bit ASCII across all `.typ` files).
2. Create `lean/<Library>.lean` and `lean/<Library>/*.lean`, and add a matching `[[lean_lib]]` entry (`globs = ["<Library>.*"]`, `dynlibs = ["WebMeta:shared"]`, `plugins = ["Tools.ProofCapture:shared"]`) plus defaultTarget/needs entries in `lakefile.toml`.
3. Wire the Part into `notes/main.typ`, `notes/web.typ`, and `justfile` (`partN`, `partN-mobile`, `partN-ipad`, and `parts*`).
4. Add `textbook/part<NN>/SOURCES.md` following the unified schema in `textbook/README.md` and register it in `textbook/README.md` and `README.md`.
5. Verify with `just verify` and `just web-data`.

## Repository Architecture Notes

- All sixteen Parts compose into one unified book (`notes/main.typ`) and one web bundle (`notes/web.typ`), while keeping standalone per-Part PDFs (`just part1` .. `just part16`).
- Lean formalizations are organized into sixteen semantic libraries (`Foundations` through `TheoreticalComputerScience`), one per Part, with zero `sorry`/`admit` enforced by `just verify`.
- All `.typ` files under `notes/` adhere to strict 7-bit ASCII (`<= 0x7F`); accented names and typographic punctuation use Typst escapes (`--`, `---`, `#("\u{...}")`).

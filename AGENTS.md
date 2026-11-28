# Repository Guide for Agents

Progressively disclosed map of this repository (`math/`): a 16-Part mathematics textbook in Typst (`notes/`), companion Lean 4 + mathlib libraries (`lean/`), bibliographic provenance (`textbook/`), and a Rust + React web edition (`backend/`, `frontend/`). Start here, then open only the disclosed doc matching your task branch.

## Progressive Disclosure Map

Open the target file when your task enters its branch:

| Task branch | Authoritative paths | Disclosed reference |
| --- | --- | --- |
| Editing or writing mathematical prose, proofs, exercises, or Part Overviews | `notes/parts/<NN-slug>/{frontmatter,core,extended,references}.typ` | [`notes/AUTHORING.md`](notes/AUTHORING.md) |
| Changing book/web composition, adding a Part, or configuring PDF/mobile/iPad/Lean builds | `notes/main.typ`, `notes/web.typ`, `notes/parts/*/content.typ`, `justfile`, `lakefile.toml` | [`docs/DEVELOPMENT.md`](docs/DEVELOPMENT.md) |
| Auditing display equations, overflow, inline-vs-display math, or subscript/delimiter lint | `notes/common/tools/*.py` | [`notes/common/tools/MATH-LAYOUT.md`](notes/common/tools/MATH-LAYOUT.md) |
| Modifying page geometry, headings, theorem boxes, or print/mobile/iPad layout rules | `notes/common/template.typ`, `notes/common/book/` | [`notes/common/book/DESIGN.md`](notes/common/book/DESIGN.md) |
| Changing syntax-highlighted code/Lean block rendering in Typst | `notes/common/code/`, `notes/common/lean.typ` | [`notes/common/code/DESIGN.md`](notes/common/code/DESIGN.md) |
| Adding or editing commutative / TikZ diagrams | `notes/common/diagram/tex/*.tex`, `notes/common/diagram/build.py`, `notes/common/diagrams.typ` | [`notes/common/diagram/DESIGN.md`](notes/common/diagram/DESIGN.md) |
| Editing Lean 4 modules, `@[book_ref]` tags, snippet markers, or Blueprint/proof-browser extraction | `lean/<Library>/`, `lean/WebMeta.lean`, `lean/Tools/`, `lakefile.toml` | [`docs/DEVELOPMENT.md`](docs/DEVELOPMENT.md) (Lean 4 Integration) |
| Changing the Rust HTML site builder, Tantivy search index, or HTTP server | `backend/Cargo.toml`, `backend/crates/{core,builder,server}/` | Read crate sources directly (`backend/crates/builder/src/`, `backend/crates/server/src/`) |
| Changing the React reader UI, Blueprint graph, Lean proof browser, or build-time MathJax | `frontend/package.json`, `frontend/src/`, `frontend/scripts/render-math.mjs` | [`frontend/README.md`](frontend/README.md) |
| Updating external textbook citations, licenses, or source provenance | `textbook/part01..16/SOURCES.md`, `notes/parts/*/references.typ` | [`textbook/README.md`](textbook/README.md) |

## Whole-Repo Invariants

- **Composition lockstep**: Every Part's Core and Extended chapter/overview lists are declared in both `notes/parts/<NN-slug>/content.typ` (print) and `notes/web.typ` (web bundle). Update both whenever adding, removing, or reordering chapters or overview files. Each Part keeps symmetric Core (`frontmatter/motivation.typ`, `reading-map.typ`, `notation.typ`) and Extended (`extended/motivation.typ`, `reading-map.typ`, optional `notation.typ`) overviews—Core overviews describe only Core chapters.
- **Strict 7-bit ASCII in Typst**: Keep every `.typ` file under `notes/` strictly ASCII (`<= 0x7F`). Write dashes as `--`/`---`, accented letters as `#("\u{...}")`, and math symbols via Typst 0.15 `sym.*` names.
- **Lean proof & snippet integrity**: Every module under `lean/` (excluding `lean/Tools/`) compiles with zero `sorry` and zero `admit`. Typst `#lean-source` / `#lean-snippet` calls resolve `-- BEGIN: <name>` / `-- END: <name>` markers at compile time—keep markers paired and unique.
- **Provenance boundary**: Cite external textbooks in `textbook/part<NN>/SOURCES.md` and `references.typ`; keep third-party PDFs and copied source prose out of tracked files.
- **Build artifacts**: All generated outputs (PDFs, compiled diagrams, `web-raw`, `web-data`, `lean-index`, `blueprint`) live under gitignored `build/`. Run `just diagrams` (or let `just book`/`just partN` invoke it) rather than committing compiled figures.
- **Rust backend safety**: `backend/Cargo.toml` enforces `unsafe_code = "forbid"` workspace-wide.

## Verification Gates

Run the narrowest gate covering your change; run `just verify` when changes cross Typst, Lean, and build boundaries.

- **Single Part PDF**: `just partN` (e.g. `just part16`)
- **Complete book PDF**: `just book` (`build/math-notes.pdf`)
- **Web HTML export / full site data**: `just web-raw` / `just web-data`
- **Lean module / library / all**: `lake build <Lib.Module>` / `lake build <Lib>` / `just lean`
- **Rust backend**: `cargo test --manifest-path backend/Cargo.toml`
- **Frontend**: `pnpm --dir frontend typecheck && pnpm --dir frontend lint && pnpm --dir frontend build`
- **Full repository gate** (book + all 16 Parts + Lean + `sorry`/`admit` check): `just verify`

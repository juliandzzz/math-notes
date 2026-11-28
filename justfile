# Project entrypoint.
#
#   just book                  build the complete book -> build/math-notes.pdf
#   just book-mobile           build the mobile book -> build/math-notes-mobile.pdf
#   just mobile                alias for book-mobile
#   just book-ipad             build the iPad book -> build/math-notes-ipad.pdf
#   just ipad                  alias for book-ipad
#   just partN                 build one Part -> build/math-notes-partN.pdf
#   just partN-mobile          build one Part for mobile -> build/math-notes-partN-mobile.pdf
#   just partN-ipad            build one Part for iPad -> build/math-notes-partN-ipad.pdf
#   just parts                 build the sixteen standalone Part PDFs
#   just parts-mobile          build the sixteen mobile Part PDFs
#   just parts-ipad            build the sixteen iPad Part PDFs
#   just verify                build the book, all standalone Parts, and Lean
#
# `book` is the canonical publication output. Each Part keeps an independent
# entry point; unified and standalone documents compose the same content modules.
# Sources live under notes/; the project root is the repository root so that
# `/lean/...` snippet paths and `/notes/...` imports resolve.
#
# `book` and every Part recipe depend on `diagrams`, so stale LaTeX figures are
# compiled into build/diagram/ before Typst runs. Nothing generated is tracked.

# Typst writes tagged (accessible) PDFs by default. For this book the tag structure
# tree and its per-page MCID tables cost more than the typeset content itself
# (49.5 MB against 15.8 MB for the same 1692 pages), so every build disables it.
# Override per run when a tagged file is needed, e.g. `just pdf-flags="" book`.
pdf-flags := "--no-pdf-tags"

default: book

# ── Canonical output ───────────────────────────────────────────────────────
# One cover, one global contents, one continuous page count, the sixteen Parts
# in order, and each Part's selected solutions following the notes they answer.
#
# Build the unified book; stale diagrams are compiled first.
book: diagrams
    mkdir -p build
    typst compile --root . {{pdf-flags}} notes/main.typ build/math-notes.pdf

# ── Mobile edition builds ──────────────────────────────────────────────────
# The mobile edition is the iPad edition with the phone's page shape: the same
# 158mm width, 11.5pt typography and table sizing, but the height re-derived
# as 158mm * 730 / 393. 730pt, not 852-59-34: the reader centres the page
# vertically, so half the leftover has to clear the 59pt Dynamic Island by
# itself, which caps the height at 852-2*59 = 734pt. 730 leaves 61pt above
# and below - 2pt of slack under the island, well clear of the 34pt home bar.
# Margins are tighter than the iPad's (4mm/6mm against 6mm/8mm) because the
# screen is the whole medium on a phone.
mobile: book-mobile

book-mobile: diagrams
    mkdir -p build
    typst compile --root . {{pdf-flags}} --input target=mobile notes/main.typ build/math-notes-mobile.pdf

# ── iPad edition builds ────────────────────────────────────────────────────
# The iPad edition is formatted for comfortable reading on 10.9" iPads.
# The page carries the device's actual ratio (1640 x 2360, 0.696), not the
# nominal 4:3: 158mm x 227mm, 6mm/8mm margins, and 11.5pt typography.
ipad: book-ipad

book-ipad: diagrams
    mkdir -p build
    typst compile --root . {{pdf-flags}} --input target=ipad notes/main.typ build/math-notes-ipad.pdf

# ── Standalone Part builds ────────────────────────────────────────────────
# Every Part has a numbered source directory (notes/parts/NN-theme) and an
# independent entry point. `_part` is the single implementation; the named
# recipes below are stable entry points, and the mobile and iPad editions call
# the same implementation with a different target. All editions write
# build/math-notes-partN[-mobile|-ipad].pdf.
_part n target="print": diagrams
    #!/usr/bin/env bash
    set -euo pipefail
    src=$(echo notes/parts/$(printf '%02d' {{n}})-*/main.typ)
    mkdir -p build
    case "{{target}}" in
      print)
        typst compile --root . {{pdf-flags}} "$src" "build/math-notes-part{{n}}.pdf" ;;
      mobile|ipad)
        typst compile --root . {{pdf-flags}} --input "target={{target}}" "$src"           "build/math-notes-part{{n}}-{{target}}.pdf" ;;
      *)
        echo "unknown target '{{target}}': use print, mobile or ipad" >&2
        exit 2 ;;
    esac

part1: (_part "1")
part2: (_part "2")
part3: (_part "3")
part4: (_part "4")
part5: (_part "5")
part6: (_part "6")
part7: (_part "7")
part8: (_part "8")
part9: (_part "9")
part10: (_part "10")
part11: (_part "11")
part12: (_part "12")
part13: (_part "13")
part14: (_part "14")
part15: (_part "15")
part16: (_part "16")

# Retain the original named command for the standalone course.
discrete-mathematics: part12

# Compile all sixteen standalone Parts.
parts: part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16

# ── Standalone Part mobile builds ──────────────────────────────────────────

part1-mobile: (_part "1" "mobile")
part2-mobile: (_part "2" "mobile")
part3-mobile: (_part "3" "mobile")
part4-mobile: (_part "4" "mobile")
part5-mobile: (_part "5" "mobile")
part6-mobile: (_part "6" "mobile")
part7-mobile: (_part "7" "mobile")
part8-mobile: (_part "8" "mobile")
part9-mobile: (_part "9" "mobile")
part10-mobile: (_part "10" "mobile")
part11-mobile: (_part "11" "mobile")
part12-mobile: (_part "12" "mobile")
part13-mobile: (_part "13" "mobile")
part14-mobile: (_part "14" "mobile")
part15-mobile: (_part "15" "mobile")
part16-mobile: (_part "16" "mobile")

# Compile all sixteen standalone Parts in mobile format.
parts-mobile: part1-mobile part2-mobile part3-mobile part4-mobile part5-mobile part6-mobile part7-mobile part8-mobile part9-mobile part10-mobile part11-mobile part12-mobile part13-mobile part14-mobile part15-mobile part16-mobile

# ── Standalone Part iPad builds ────────────────────────────────────────────

part1-ipad: (_part "1" "ipad")
part2-ipad: (_part "2" "ipad")
part3-ipad: (_part "3" "ipad")
part4-ipad: (_part "4" "ipad")
part5-ipad: (_part "5" "ipad")
part6-ipad: (_part "6" "ipad")
part7-ipad: (_part "7" "ipad")
part8-ipad: (_part "8" "ipad")
part9-ipad: (_part "9" "ipad")
part10-ipad: (_part "10" "ipad")
part11-ipad: (_part "11" "ipad")
part12-ipad: (_part "12" "ipad")
part13-ipad: (_part "13" "ipad")
part14-ipad: (_part "14" "ipad")
part15-ipad: (_part "15" "ipad")
part16-ipad: (_part "16" "ipad")

# Compile all sixteen standalone Parts in iPad format.
parts-ipad: part1-ipad part2-ipad part3-ipad part4-ipad part5-ipad part6-ipad part7-ipad part8-ipad part9-ipad part10-ipad part11-ipad part12-ipad part13-ipad part14-ipad part15-ipad part16-ipad

# ── Diagrams ──────────────────────────────────────────────────────────────
# The .tex files under notes/common/diagram/tex are the source of truth. Their
# PDFs are build output: `diagrams` compiles them into build/diagram/, which is
# where notes/common/diagrams.typ and the Hall figure look for them. Every
# target that embeds a diagram depends on this recipe, so `just book` compiles
# whatever is stale first and a fresh checkout needs no committed binaries.
#
# The recipe is an ordinary make-style incremental rule: a source is recompiled
# only when its PDF is missing or older than the source. Compilation is fanned
# out across `nproc` workers because a standalone tikz-cd figure is a tiny,
# independent pdflatex run — the 71 sources take a few seconds in parallel
# instead of ~21 s serially.
#
# `-halt-on-error` keeps a broken figure from silently leaving a stale PDF: the
# worker exits non-zero and the recipe stops. Each worker compiles into a
# private temporary directory, so parallel runs never share aux files, and only
# a successful PDF is moved into place.

# Recompile stale tikz-cd sources into build/diagram/.
diagrams:
    ./notes/common/diagram/build.py

# ── Lean ──────────────────────────────────────────────────────────────────
# Verify every module in lean/ against the existing local mathlib checkout.
lean:
    lake build

# Verify the unified book, every standalone Part, Lean, and proof-marker gate.
# `lean/Tools/` holds the extractor, whose source names the two marker words it
# looks for, so the gate scans the formalisation only.
verify: book parts lean
    @if grep -RnwE --include='*.lean' --exclude-dir=Tools 'sorry|admit' lean/; then echo 'unfinished proof marker found' >&2; exit 1; else status=$?; test "$status" -eq 1; fi

# ── Web Site (Rust + React + Lean) ────────────────────────────────────────
# The site is built from three inputs: the bundled HTML export of notes/web.typ,
# the compiled SVG diagrams, and the Lean index extracted by lake.

# Recompile diagram sources as SVG into build/diagram/svg.
diagrams-svg:
    ./notes/common/diagram/build.py --svg

# Bundle the Typst web document into build/web-raw.
web-raw: diagrams-svg
    typst compile --root . --features html,bundle -f bundle notes/web.typ build/web-raw

# Assemble the rich Lean declaration index from successful compiler captures.
lean-extract:
    lake -q exe lean_extract build/lean-index

# Read only compiled Lean metadata for Blueprint coverage.
lean-blueprint:
    lake -q exe lean_extract --blueprint build/blueprint-refs.json

# Build the React frontend into frontend/dist.
frontend:
    pnpm --dir frontend build

# Build the release notes-builder and notes-server binaries.
backend:
    cargo build --manifest-path backend/Cargo.toml --release

# Publish just the Blueprint graph without reading or overwriting web-data.
blueprint: web-raw lean-blueprint backend
    ./backend/target/release/notes-builder --web-raw build/web-raw --blueprint-refs build/blueprint-refs.json --blueprint-out build/blueprint

# Assemble the web data bundle from the web export, diagrams, Lean index, and build-time MathJax v4.
web-data: web-raw lean-extract backend
    ./backend/target/release/notes-builder --web-raw build/web-raw --diagrams build/diagram/svg --lean-index build/lean-index --out build/web-data
    node frontend/scripts/render-math.mjs --data-dir build/web-data --cache-dir build/math-cache

# Full local build: frontend plus web data and release binaries.
web-build: frontend web-data

# Serve the built site on the given address.
web-serve bind="127.0.0.1:4100":
    ./backend/target/release/notes-server --bind {{bind}} --data-dir build/web-data --web-dist frontend/dist --downloads-dir build

# Ask the running site server to reload its data.
web-reload:
    curl -fsS -X POST http://127.0.0.1:4100/internal/reload

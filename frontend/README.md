# Math Notes — web reader

A self-contained single-page frontend for the _Math Notes_ textbook and its Lean 4
companion. It renders the Typst-generated chapter HTML in a reading surface that React
never reconciles, and layers hover previews, a Lean proof inspector, a Blueprint coverage
graph, and command-palette search on top.

The app is a static bundle: it owns no build data and talks only to the Axum API on
`http://127.0.0.1:4100`.

## Stack

| Concern         | Choice                                                                                                            |
| --------------- | ----------------------------------------------------------------------------------------------------------------- |
| Package manager | pnpm 12                                                                                                           |
| Bundler         | Vite 8 (Rolldown + Oxc)                                                                                           |
| UI              | React 19 + TypeScript                                                                                             |
| Styling         | Tailwind CSS 4 (`@tailwindcss/vite`, Oxide + Lightning CSS) plus a hand-written design system in `src/styles.css` |
| Lint / format   | Biome 2                                                                                                           |
| Panels          | `react-resizable-panels` 4                                                                                        |
| Popups          | `@floating-ui/react`                                                                                              |
| Command palette | `cmdk`                                                                                                            |
| Icons           | `lucide-react`                                                                                                    |

Vite runs React Compiler in its default inference mode in both development and production.
Write ordinary components and Hooks; no `"use memo"` directive is required. Use Babel 7
with Compiler 1.0: Babel 8 caused the compiler to skip components with defaulted props.

## Scripts

```bash
pnpm install
pnpm dev        # Vite dev server on :5173, proxying /api, /assets/diagrams, /downloads
pnpm build      # tsc --noEmit && vite build -> dist/
pnpm preview    # serve dist/ on :4173 with the same proxies
pnpm typecheck  # tsc --noEmit
pnpm lint       # biome check .
pnpm format     # biome check --write .
```

`vite.config.ts` proxies `/api`, `/assets/diagrams`, and `/downloads` to
`http://127.0.0.1:4100` in both `server` and `preview`, so a running Axum server is all
the frontend needs. Bundle assets are emitted under `/static/` so they never collide with
the server's `/assets/diagrams` route. Set `VITE_API_BASE` to point at a different origin.

## Routes

Every route is a real URL, served by the SPA fallback and navigated by a small History API
router (`src/lib/router.tsx`) with push/replace/pop tracking; browser Back and Forward work
and in-app links never reload the document.

| Route                               | View                                                  |
| ----------------------------------- | ----------------------------------------------------- |
| `/`                                 | Book title, contents by Part, and last opened chapter |
| `/read/<slug>` (+ `#<hash>`)        | Chapter reader with optional outline and Lean source  |
| `/lean`                             | Lean module browser                                   |
| `/lean/<module>` (+ `?decl=<name>`) | Module source with tactic states                      |
| `/blueprint`                        | Coverage dashboard, dependency graph                  |

## What it consumes

The locked API contract is the only integration point: `/api/manifest`, `/api/page/{slug}`,
`/api/ref/{label}`, `/api/search`, `/api/lean/*`, and `/api/blueprint`. Types in
`src/lib/types.ts` mirror those payloads field for field; do not widen them locally.

Page HTML arrives in `PagePayload.html` and is written into the reading surface with
`innerHTML` in a layout effect, so thousands of MathML nodes stay outside React's tree.
Everything interactive inside that subtree is handled by delegated listeners:
`a[data-ref]` previews a cross-reference on hover, focus, or tap; use “Open reference”
to follow it. `[data-lean-label]`, `.lean-inline-ref`, and the “Lean source” action
on `.lean-snippet` open the source panel. Other same-origin `/read/...` links navigate
in place.

The reader sidebar keeps its book filter above two tabs with a shared content area.
Typing in the filter selects The book; only the visible chapter outline tracks scrolling.

The [active heading store](src/lib/activeHeading.ts) belongs to a single reader instance.
The reading pane reports scroll position as a chapter/heading pair; only the chapter
outline subscribes, so highlighting doesn’t re-render the reader or whole-book TOC.

## Structure

```
src/
  App.tsx              shell, route switch, error boundary, Cmd+K binding
  components/          reader chrome (top bar, TOC, outline rail, settings, drawers)
    lean/              inspector, tokenized code view, infoview, hover tooltips
  lib/                 api client, router, hooks, theme, storage, sanitizers, graph layout
  pages/               Home, Read, Blueprint, Lean, LeanModule, NotFound
  styles.css           design tokens (light-dark()), Typst MathML rules, component styles
```

[`styles/motion.css`](src/styles/motion.css) owns the sampled SwiftUI springs and reduced-motion
policy. [`useNativeModal`](src/lib/hooks.ts) keeps native dialogs open only while their exit
transitions are running, so the browser still owns focus restoration.

## Theme and typography

Three states — System / Light / Dark — stored under `color-scheme` in `localStorage`.
Palette tokens are `light-dark()` pairs driven by `color-scheme`; the controller
(`src/lib/theme.ts`) keeps the `<meta name="color-scheme">` content authoritative so CSS
can switch without React repainting the reader. An inline script in `index.html` sets the
stored state before first paint to avoid a flash.

MathML is styled to match Typst 0.15.1 output: `mtable.aligned`, `mtable.cases`,
`mtable.multiline-equation`, `mfrac`, `mover`, and `munder` rules live in
`src/styles.css` next to the reading typography. Do not add `display: block` to MathML
elements; it changes the layout Typst already encoded.

## Verification

```bash
pnpm install && pnpm biome check . && pnpm typecheck && pnpm build
```

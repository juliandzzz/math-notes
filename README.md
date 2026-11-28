# Mathematics Notes

A self-contained mathematics textbook in sixteen Parts—built from logic and sets up through analysis, geometry, algebra, probability, numerical computing, optimization, asymptotics, and theoretical computer science—paired with checked **Lean 4** formalizations and an interactive web edition.

## What Is This?

Most comprehensive math references either skim past foundations or assume you already know half the subject. *Mathematics Notes* is written to be read straight through as a single, self-contained curriculum while staying respectful of your time:

- **Core chapters (120 chapters across 16 Parts)** build every object in strict dependency order, with worked **Selected Solutions** after every Part.
- **Extended Notes (101 notes)** take each subject past the standard syllabus into research-level mathematics, mathematical physics, and theoretical computer science.
- **Checked Lean 4 companions (228 modules, zero `sorry`/`admit`)** formalize selected lemmas, definitions, and finite models alongside the prose—explicitly scoped so you always know what is machine-checked and what is proved on paper or cited.
- **Local interactive web reader & multi-format PDFs**: browse locally in the built-in web reader with pre-rendered MathJax, full-text search, a theorem dependency Blueprint, and an interactive Lean proof browser—or compile print, iPad, and phone-sized PDFs.

## Curriculum Overview

Each Part opens with a Motivation, Reading Map, and Notation guide for both its Core chapters and its Extended Notes.

### Foundations, Logic & Structure

| Part | Subject | Highlights |
| --- | --- | --- |
| **I** | [Foundations of Mathematics](notes/parts/01-foundations/) | First-order logic, sets, relations, induction, Tarski semantics, completeness; cardinals, model theory, sequent calculus |
| **II** | [Category Theory and Universal Constructions](notes/parts/02-category-theory/) | Categories, functors, Yoneda, limits, adjunctions; monads, Kan extensions, monoidal/TQFT categories, $\infty$-categories & HoTT |
| **III** | [Computability and Type Theory](notes/parts/03-logic-computability/) | Formal arithmetic, Turing machines, Gödel incompleteness, undecidability, lambda calculus; dependent types, Lawvere, PL semantics & verification |
| **IV** | [Algebra and Representation Theory](notes/parts/04-algebra-representation/) | Groups, rings, modules, Galois theory, linear operators, representations; universal algebra, infinite-dim Lie algebras, VOAs, quantum groups |
| **V** | [Topology and Homological Algebra](notes/parts/05-topology-homology/) | Metric & topological spaces, fundamental group, covering spaces, singular homology, abelian categories; higher homotopy, spectral sequences, condensed math, $K$-theory |

### Analysis, Differential Equations & Geometry

| Part | Subject | Highlights |
| --- | --- | --- |
| **VI** | [Real Analysis, Measure Theory, and Functional Analysis](notes/parts/06-real-analysis/) | Completeness, Riemann & Lebesgue integration, Banach/Hilbert spaces, $L^p$ & Radon–Nikodym; spectral theory, $C^*$/von Neumann algebras, NCG, rigorous QM |
| **VII** | [Complex and Harmonic Analysis](notes/parts/07-complex-harmonic-analysis/) | Holomorphic functions, Cauchy & residues, conformal maps, Fourier series/transform, distributions & Sobolev spaces; singular integrals, microlocal analysis, Riemann surfaces, SCV/Kähler |
| **VIII** | [Differential Equations and Dynamics](notes/parts/08-differential-equations/) | ODE flows, bifurcations, Hamiltonian & variational mechanics, core PDEs; Green functions, semigroups, dispersive PDEs, KAM, integrable systems, AQFT, fluid dynamics |
| **IX** | [Geometry and Lie Theory](notes/parts/09-differential-geometry/) | Smooth manifolds, Lie groups, differential forms, connections, Riemannian curvature, de Rham cohomology; spinors, gauge theory, Atiyah–Singer, BV quantization, Morse–Floer, mathematical GR |
| **X** | [Number Theory and Arithmetic Geometry](notes/parts/10-algebraic-geometry/) | Commutative algebra, affine/glued schemes, projective varieties, Dedekind domains, local fields, class groups; `Proj`, Grothendieck Galois theory, $L$-functions, elliptic curves, étale cohomology, Langlands |

### Probability, Discrete Mathematics & Computation

| Part | Subject | Highlights |
| --- | --- | --- |
| **XI** | [Probability and Statistics](notes/parts/11-probability-statistics/) | Measure-theoretic probability, martingales, Brownian motion, Itô calculus, mathematical statistics; ergodic theory, large deviations, information geometry, random matrices, SLE/SPDE, statistical mechanics |
| **XII** | [Discrete Mathematics](notes/parts/12-discrete-mathematics/) | Enumeration, graph theory, extremal & probabilistic combinatorics, spectral expanders, treewidth, distributed graph algorithms; species/matroids, additive combinatorics, graphons, fault-tolerant distributed topology |
| **XIII** | [Numerical Analysis and Scientific Computing](notes/parts/13-numerical-analysis/) | Floating-point arithmetic, conditioning & backward stability, quadrature, dense/Krylov linear algebra, ODE/PDE schemes; computational physics, FEEC, randomized NLA & inverse problems |
| **XIV** | [Optimization and Optimal Control](notes/parts/14-optimization-control/) | Convex geometry, duality & KKT, first-order/Newton/LP/integer methods, dynamic programming, Pontryagin & HJB; tropical/symplectic views, optimal transport, SDP & minimax |
| **XV** | [Asymptotic Methods and Perturbation Theory](notes/parts/15-asymptotic-methods/) | Uniform scales, Laplace/stationary-phase/steepest-descent integrals, boundary layers, multiple scales, WKB; Borel resurgence, geometric singular perturbation, homogenization |
| **XVI** | [Theoretical Computer Science](notes/parts/16-theoretical-computer-science/) | Automata, circuits, P/NP/PSPACE/PH, derandomization, IP & PCP, approximation, cryptography, quantum computation; Boolean Fourier, coding, learning, barriers, AGT, lattices, SNARKs/MPC, fine-grained & online learning |

## Building & Reading Locally

To build PDFs, verify Lean proofs, or run the web edition locally, install the tools for the workflow you want and run the matching `just` recipe:

### Build PDFs

Requires `typst`, `just`, `python3`, and `pdflatex` with `tikz-cd` (for commutative diagrams).

```sh
just book            # Complete book PDF -> build/math-notes.pdf
just book-ipad       # iPad-proportioned PDF -> build/math-notes-ipad.pdf
just book-mobile     # Phone-proportioned PDF -> build/math-notes-mobile.pdf
just part16          # Single standalone Part -> build/math-notes-part16.pdf
just parts           # All sixteen standalone Part PDFs
```

### Verify Lean 4 Companions

Requires `elan` / `lake` matching [`lean-toolchain`](lean-toolchain) and the local dependency checkouts configured in [`lakefile.toml`](lakefile.toml).

```sh
just lean            # Check all 16 Lean 4 libraries (lake build)
just verify          # Full check: book + all Parts + Lean + sorry/admit gate
```

### Run the Web Edition Locally

Requires `pdf2svg`, `cargo` (Rust), and `pnpm` + `node` (React + MathJax).

```sh
just web-build       # Build frontend, Rust builder/server, and static site data
just web-serve       # Serve locally at http://127.0.0.1:4100
```

## Repository Tour & Documentation

- **[`notes/`](notes/)** — Typst textbook sources (`main.typ`, `web.typ`, shared templates/diagrams in `common/`, and `parts/01..16/`). See [`notes/AUTHORING.md`](notes/AUTHORING.md) for writing and formatting conventions.
- **[`lean/`](lean/)** — Sixteen Lean 4 companion libraries (`Foundations` through `TheoreticalComputerScience`), plus proof-capture and Blueprint extraction tools.
- **[`backend/`](backend/)** & **[`frontend/`](frontend/)** — Rust static builder/HTTP server and React web reader. See [`frontend/README.md`](frontend/README.md) for UI development.
- **[`textbook/`](textbook/)** — Bibliographic provenance index ([`textbook/README.md`](textbook/README.md)) linking each Part's `SOURCES.md`. Local reference PDFs are personal gitignored copies and are never distributed here.
- **[`docs/DEVELOPMENT.md`](docs/DEVELOPMENT.md)** — Maintainer guide covering build entrypoints, Lean snippet extraction, Blueprint generation, and adding a new Part.

## For AI Agents

Working in this repository with a coding agent? Start at **[`AGENTS.md`](AGENTS.md)**—a compact, progressively disclosed pointer index mapping every subsystem, repository-wide invariant, and verification gate.
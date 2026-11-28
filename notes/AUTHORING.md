# Book-Wide Authoring Contract

This document is the authoritative pedagogical and structural contract for all
sixteen Parts of *Mathematics Notes*. (Earlier Part-local `AUTHORING.md`,
`README.md`, and `CHANGES.md` files have been retired in favour of this single
contract, `docs/DEVELOPMENT.md`, and `textbook/part01..16/SOURCES.md`.)

---

## 1. Reader Model and the Two-Layer Context Contract

This book is a **standalone, self-study mathematics textbook**, not an
executive summary or a set of skeletal companion notes. Every chapter must
explicitly separate two layers of reader context:

1. **Informal Baseline (Assumed Intuition — Baseline A).**
   The reader has prior informal exposure to undergraduate single- and
   multivariable calculus, basic matrix algebra, and elementary programming or
   informal proof reasoning.
   - **Use this baseline** to motivate definitions quickly, highlight where
     naive intuition breaks, and build concrete analogies.
   - **Do not** waste space on tedious elementary hand-holding (e.g., drilling
     trivial truth-table arithmetic or reiterating routine dictionary meanings
     of familiar terms).
   - **Never** treat informal background as a logical justification inside a
     Core proof, and **never** print internal authoring labels (such as
     "Baseline A") in reader-facing chapter prose—refer naturally to "informal
     intuition" or "as an informal analogy."

2. **Formal Core (From-Zero Strict Self-Containment).**
   Every mathematical object, construction, and theorem relied upon in a Core
   proof must be formally defined and established inside earlier Core chapters
   (or explicitly isolated in a `#reference-note` when an external proof is
   cited rather than reproduced).
   - **No hidden background theorems:** Do not assume multivariable Fréchet
     derivatives, direct limits, paracompactness, spectral radius formulas, or
     matrix factorization algorithms without a Core construction.
   - **No Core → Extended back-dependencies:** Because all Extended Notes are
     placed after Part XV in `notes/main.typ`, a Core chapter may never depend
     on an Extended Note for a required definition or lemma.
   - **No intra-Part forward leaks:** Do not invoke terminology defined in a
     later chapter of the same Part (e.g., citing natural-deduction rule names
     in Part I Ch. 1 before Ch. 8) unless explicitly fenced as an optional
     forward signpost that the reader can ignore on first reading.

---

## 2. Calibrating Pacing by Chapter Kind

Information density should match **conceptual novelty**, not a uniform line
quota:

- **Type 1 — Formalizing Familiar Intuition** (e.g., Part I logic/sets/relations/
  functions, Part VI Chs. 1–4 single-variable real analysis).
  Give complete, crisp formal definitions and rigorous proofs, but keep prose
  focused on *why formalization is needed and where informal intuition fails*
  (material implication, completeness of `R` vs. `Q`, pointwise vs. uniform
  convergence). Avoid slow, repetitive walkthroughs of trivial manipulations.

- **Type 2 — Building New Mental Models** (e.g., Part II category theory and
  Yoneda, Part III incompleteness and type theory, Part IV modules/Galois/
  representation theory, Part V homology, Part VI measure theory and functional
  analysis, and Parts VII–XV).
  Assume **zero prior intuition** for the new conceptual framework. Unpack each
  new abstraction deliberately with motivating failures, worked toy examples,
  counterexamples, and proof strategies before formal derivations.

---

## 3. Chapter Opening and Context Interfaces

Replace "expert abstract" chapter openings (which front-load every undefined
term in the chapter into one dense paragraph) with a learner-facing entry:

1. **Problem Hook (1–2 short paragraphs, zero undefined jargon).**
   Start strictly inside what the reader already knows. Name a concrete
   limitation, failure, or unanswered question that earlier tools cannot solve.
   - *Bad:* Opening a homology chapter by naming singular chains, Mayer–Vietoris,
     cup product rings, and de Rham cohomology before defining a simplex.
   - *Good:* Asking why `pi_1` cannot distinguish `S^2` from `S^3` and why
     replacing nonabelian loops with linear algebra over formal sums of
     simplices breaks that deadlock.
   - Move the bird's-eye synthesis of all new concepts to the **end of the
     chapter** (a short synthesis paragraph plus `#key-idea`).

2. **`#prerequisites[...]` Block (immediately after the Problem Hook).**
   State in 2–4 concise items:
   - which exact earlier Core definitions/theorems (with `@label` or
     `#part-ref`) are formally required;
   - what informal background (if any) is used purely for intuition.

3. **`#reading-guide((...))` Table** (retained for reference mapping, placed
   after `#prerequisites`).

4. **Inline `#recall("Topic")[...]` Blocks.**
   Whenever a chapter invokes a Core definition from more than two Parts
   earlier (or a subtle earlier construction inside the same Part), place a
   2–4 line `#recall` right before its first substantial use so the reader
   does not need to page backward.

---

## 4. Concept Budget and the Five-Step Pedagogical Arc

**Concept budget replaces fixed short-line limits.**
- Target **3–5 primary new mental models** per Core chapter. If a chapter
  genuinely requires more, either expand it generously with clear internal
  section boundaries or split it into two chapters; push secondary variants
  and generalizations into `#remark`, `#reference-note`, or Extended Notes.
- Never shrink explanations to hit a 100–150 line ceiling while keeping the
  same theorem checklist.

**Five-step pedagogical arc for every primary new concept:**
1. **Motivating failure:** Show concretely what breaks without the new idea.
2. **Toy example first (or immediately after):** Compute a minimal, hand-
   checkable example before proving general theorems (e.g., `Q(sqrt(2))` and
   `Q(cbrt(2))` in Galois theory; continuous vs. constant functions before
   the sheaf axiom; a `2 x 2` matrix before general pivoted LU bounds).
3. **Formal definition + anatomy:** State the complete definition with all
   hypotheses, then unpack *why each clause is there*, ideally with a minimal
   counterexample showing what fails when a clause is dropped. Whenever a
   `#definition` (or a theorem/proposition statement) expresses a relational,
   logical, or quantifier-structured condition (such as validity, bounds,
   injectivity, compactness, or homomorphisms), pair the plain-English phrasing
   with an explicit symbolic/quantified characterization (`forall`, `exists`,
   `<=>`, `==>`) so quantifier order, scope, and negation are immediately
   visible at a glance. Keep metalanguage arrows (`==>`, `<=>`) visually
   distinct from object-language connectives (`->`, `<->`) in logic chapters,
   break long quantified displays to stay within the iPad measure (`413.9pt`),
   and never force artificial symbols onto purely conceptual or informal
   definitions (such as *proposition* or *algorithm, informally*).
4. **Strategy before proof:** For any proof longer than ~8 lines, state the
   2–3 sentence proof idea (what construction or reduction drives it) before
   executing the full step-by-step `#proof`. Break multi-stage arguments into
   named lemmas instead of 12-line compressed `#proof-sketch` walls.
5. **End-of-chapter synthesis:** Close the mathematical exposition (before
   Exercises) with a concise `#key-idea` tying the new tools back to the
   opening Problem Hook and naming the interface exported to later chapters.

**Anti-waterfall invariants (hard gates for chapter review):**
- **No zero-example Core chapters:** Every Core chapter that introduces
  definitions or theorems must include concrete worked `#example` blocks.
- **No unbuffered formal waterfalls:** Never stack three or more
  `#definition` / `#theorem` / `#proposition` / `#lemma` blocks back-to-back
  without intervening motivating prose, anatomical commentary, or an `#example`.
- **No outline-only prose chapters:** Major mathematical objects and algorithms
  (e.g., numerical factorizations, iterative methods, asymptotic expansions)
  must be formally defined in `#definition` blocks rather than name-dropped
  inside summary paragraphs.

---

## 5. Dependency Gate and Proof-Status Honesty

Before considering any chapter complete, verify:

- **Term provenance:** Every technical term used in a statement or proof
  traces to exactly one of: (a) an earlier Core chapter, (b) an earlier
  definition in the same chapter, or (c) an inline self-contained construction
  in the current section. Informal terms appear only in prose motivation and
  are clearly labeled as informal.
- **Proof status honesty:**
  - `#proof`: complete under its stated hypotheses; every hypothesis used is
    visible in the proof.
  - `#proof-sketch`: allowed only when a routine or lengthy technical detail is
    explicitly deferred; must name the exact omitted step and cite a verified
    source.
  - `#reference-note`: marks results cited without proof and records verified
    references.
- **Preserve public labels:** When rewriting an existing chapter, keep every
  existing `<label>` attached to its corresponding chapter, section,
  definition, theorem, example, remark, or exercise so cross-Part references
  and `Selected Solutions` stay intact.
- **Lean companions:** Keep `#lean-source` / `#lean-snippet` blocks anchored
  directly beside the mathematical concept they formalize, with a short
  bridging sentence explaining what matches the prose and what differs in
  mathlib's formulation.

---

## 6. Typst 0.15.1 Authoring and Verification Checklist

- Shared environments exported by `/notes/common/template.typ`:
  `definition`, `theorem`, `proposition`, `lemma`, `corollary`, `example`,
  `exercise`, `remark`, `key-idea`, `reference-note`, `prerequisites`,
  `recall`, `proof`, `proof-sketch`, `proof-tree`, `solution`, `lean-source`.
- Use Typst math mode (`$...$`) for all mathematics; never wrap mathematical
  formulas in raw backticks. Quote multi-letter math operators or use
  `op("Spec")`, `upright("Spec")`, etc., consistently with the Part's
  `frontmatter/notation.typ`.
- **Typst 0.15.1 math/markup traps (hard rules):**
  - Use `overline(...)` (never `bar(...)`, which renders vertical bars `|...|`).
  - Separate letter-starting subscripts/superscripts from a following `(` or `[`
    with a space or braces (`f_i (x)`, `R^M (n, m)`, `C_c^infinity (Omega)`,
    `FF_p [x]`, `EE_theta [X]`); otherwise Typst pulls the argument into the
    script. (Digit-only scripts such as `f_1(x)` or `L^2(P)` are safe.)
  - Place primes on the base before subscripts (`x'_1`, `nu'_1`, `f''_2`),
    never `x_1'` (which lowers the prime into the subscript); parenthesize an
    intentionally primed index as `x_(a')`.
  - Group multi-token scripts with `(...)`, never LaTeX `{...}` (`S^(-1) R`,
    `K_(1,3)`).
  - Escape a literal semicolon immediately after `#part-ref(...)` or
    `#note-ref(...)` as `\;` so Typst does not consume `;` as a code
    terminator.
- Use `data-table` / `comparison-table` / `reading-guide` from shared modules;
  never add manual table strokes or vertical rules.
- **Verification gate:** After editing any chapter or shared template:
  1. Compile the standalone Part in both print (`just partN`) and iPad
     (`just partN-ipad`) editions with zero errors and zero warnings.
  2. Run `check_math_delimiters.py`, `check_math_subscripts.py`,
     `check_math_breaks.py` (sources and PDFs), and `layout_audit.py` on both
     print (`453.5pt`) and iPad (`413.9pt`) PDFs (`overflow: []`,
     `wide_display: []`).
  3. Compile the unified book (`just book`, `just book-ipad`, `just book-mobile`)
     with zero errors, zero unresolved references (`??`), and zero duplicate
     `Chapter N (Chapter N)` phrasing.
  4. Visually inspect rendered pages (`pdftopng -r 140`) to catch cramped
     layouts, awkward page breaks, or math-precedence glitches.

---

## 7. Core Self-Containment Bridges and Remediation Status

The initial 15-Part audit identified five Core self-containment gaps and four
tiers of density remediation. **All five Core bridges and all four remediation
tiers are now closed in Core** (preserving all original chapter numbers and
public `<label>` targets). This section serves as the canonical bridge registry
for future edits.

### Closed Core Self-Containment Bridges

1. **Multivariable differentiation bridge (Part VI Core → Parts VII, VIII, IX, XI, XIII, XIV, XV) — Closed:**
   Added in `notes/parts/06-real-analysis/core/ch03-differentiation.typ` under
   `<ra-u03-sec-multivariable>`, establishing Fréchet derivatives and Jacobians
   (`<ra-u03-def-frechet>`), the multivariable chain rule (`<ra-u03-thm-chain-rule>`),
   the $C^1$ criterion (`<ra-u03-prop-c1-diff>`), the multivariable mean-value
   inequality (`<ra-u03-thm-mv-ineq>`), Schwarz's symmetry of mixed partials
   (`<ra-u03-thm-schwarz>`), openness of `GL_n` (`<ra-u03-lem-gl-open>`), the
   Inverse Function Theorem (`<ra-u03-thm-ift>`), and the Implicit Function
   Theorem (`<ra-u03-thm-implicit>`). Referenced live via `#part-ref` across
   Parts VII, VIII, IX, XI, XIII, XIV, and XV.
2. **Directed and filtered colimits (Part II Core → Part X) — Closed:**
   Added in `notes/parts/02-category-theory/core/ch04-limits.typ` under
   `<co2-sec-directed-colimits>` and `<co2-def-directed-colimit>` with full
   constructions in `Set`, abelian groups, and commutative unital rings.
   `notes/parts/10-algebraic-geometry/core/ch07-sheaves-schemes.typ`
   (`<ag-c7-sec-stalks>`, `<ag-c7-def-directed-system>`, `<ag-c7-lem-direct-limit>`)
   both cross-references Part II's `<co2-sec-directed-colimits>` and gives the
   explicit ring-stalk construction inline.
3. **Paracompactness and partitions of unity (Part V Core → Part IX) — Closed:**
   Added in `notes/parts/05-topology-homology/core/ch01-metric-topological.typ`
   under `<co3-sec-paracompact>` and `<co3-def-paracompact>`, proving compact
   exhaustions, paracompactness of second-countable locally compact Hausdorff
   spaces, and continuous partitions of unity. Referenced live by Part IX
   (`notes/parts/09-differential-geometry/core/ch01-smooth-structures.typ`).
4. **Spectral radius and formal numerical definitions (Part VI Core → Part XIII) — Closed:**
   Promoted Gelfand's spectral radius formula into Core in
   `notes/parts/06-real-analysis/core/ch08-functional-analysis.typ`
   (`<co4-u4-thm-spectral-radius>`), with infinite-dimensional resolvent
   analyticity transparently cross-referenced to Extended Note 3. Part XIII Core
   was expanded from 3 to 44 `#definition` blocks formally defining all core
   numerical objects and algorithms, and cites `<co4-u4-thm-spectral-radius>`
   live in `ch06-linear-algebra.typ` and `ch07-spectral-krylov.typ`.
5. **Forward terminology leaks (Part I & Part IV) — Closed:**
   Removed the structural-recursion leak and fenced the natural-deduction
   forward signpost in `notes/parts/01-foundations/core/01-logic-proof.typ`;
   removed the premature "local ring" reference in
   `notes/parts/04-algebra-representation/core/solution/ch06-representation.typ`.

### Completed Book-Wide Density Remediation (Parts I–XV Historical Audit; Part XVI Authored Directly to Contract)

- **Tier 1 (Pilot calibration) — Completed:** `10-algebraic-geometry/core/ch07-sheaves-schemes.typ`
  served as the benchmark chapter and was upgraded alongside the full Part X Core.
- **Tier 2 (Severe compression / outline-style Parts) — Completed:** Parts VII,
  X, XIII, XIV, and XV were expanded from outline prose into full self-contained
  textbook chapters with formal `#definition` blocks, worked `#example`s, and
  complete `#proof`s (e.g., Part XIII Core grew from 1,125 to 4,092 lines and
  from 3 to 44 definitions).
- **Tier 3 (Waterfalls, expert-abstract openings, zero-example chapters) — Completed:**
  Parts IV, V, VI, VIII, IX, XI, and XII received Problem Hook openings,
  `#prerequisites` and `#recall` signposts, worked examples buffering every
  formal cluster, and end-of-chapter `#key-idea` syntheses.
- **Tier 4 (Baseline calibration & leak cleanup) — Completed:** Parts I–III
  calibrated pacing against the two-layer context contract, eliminated forward
  leaks, and repaired all Part-wide Typst rendering issues (including all
  `bar(...)` → `overline(...)` numerals in Part III).
- **Verified invariants across all 15 Parts:** 111/111 Core chapters carry
  Problem Hooks and `#prerequisites`; 0 zero-example Core chapters remain; all
  15 Parts pass `check_math_delimiters.py`, `check_math_subscripts.py`,
  `check_math_breaks.py`, and `layout_audit.py` with zero overflows across
  desktop (`453.5pt`), iPad (`413.9pt`), and mobile (`425.2pt`) unified builds.

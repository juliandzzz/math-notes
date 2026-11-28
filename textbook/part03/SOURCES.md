# Part III — Computability and Type Theory: Reference Sources

The notes in `notes/parts/03-logic-computability/` are original self-contained expositions that share their primary core references (`MLC`, `LAMR`, and `TPIL`) with Part I; see [`../part01/SOURCES.md`](../part01/SOURCES.md) for the local PDF record of `MLC`. The table below records the consulted editions and official sources across Part III's Core chapters and Extended Notes, and no local PDFs are stored in this directory (any local reading copies in `../part01/` are gitignored and never distributed with this repository).

## References

| Ref | Author(s) | Title & Edition | Official Source | License / Access | Scope Used |
| --- | --- | --- | --- | --- | --- |
| [MLC] | Jeremy Avigad | *Mathematical Logic and Computation*, 1st ed. (Cambridge University Press, 2023; ISBN 978-1-108-47875-5 / 978-1-108-77875-6; DOI 10.1017/9781108778756) | <https://www.cambridge.org/core/books/mathematical-logic-and-computation/300504EAD8410522CE0C27595D2825A2> | All rights reserved; personal copy in `../part01/` (no redistribution) | Core Chs. 1–6; Ext. Notes 1–2 (PRA, PA/HA, Q, computability, incompleteness, Presburger arithmetic, simply typed lambda calculus, dependent types) |
| [LAMR] | Jeremy Avigad et al. | *Logic and Mechanized Reasoning* (online textbook) | <https://avigad.github.io/lamr/> | Free online (cited only, no local copy; license not locally verified) | Core Chs. 1–6; Ext. Notes 1–2 (arithmetic decision procedures, coding, mechanization in Lean) |
| [TPIL] | Lean 4 Documentation | *Theorem Proving in Lean 4* (online manual) | <https://leanprover.github.io/theorem_proving_in_lean4/> | Free online (cited only, no local copy; license not locally verified) | Core Chs. 1–6; Ext. Notes 1–2 (dependent type theory, inductive types, tactics, type classes, Lean kernel and elaboration) |
| [GTL] | Jean-Yves Girard, Paul Taylor, and Yves Lafont | *Proofs and Types* (Cambridge University Press) | Publisher (Cambridge) | Cited only (no local copy) | Ext. Note 1 (System U / Girard's paradox, universe inconsistency, impredicative quantification) |
| [LS] | Joachim Lambek and Philip J. Scott | *Introduction to Higher-Order Categorical Logic* (Cambridge University Press, 1986) | Publisher (Cambridge) | Commercial (cited only, no local copy) | Ext. Note 3 (Part I §§1–11: equivalence between typed lambda-theories and Cartesian closed categories) |
| [Lawvere] | F. William Lawvere | "Diagonal arguments and cartesian closed categories" (1969) | Cited paper | Cited only (no local copy) | Ext. Note 3 (Lawvere's categorical fixed-point theorem unifying Cantor, Gödel, Tarski, halting, and the Y-combinator) |

## Extended Note 4: Programming Language Semantics, Linear Logic, Separation Logic, and Model Checking

| Ref | Author(s) | Title & Edition | Official Source | License / Access | Scope Used |
| --- | --- | --- | --- | --- | --- |
| [Plotkin-PCF] | Gordon D. Plotkin | "LCF considered as a programming language" (Theoretical Computer Science 5 (1977), 223–255) | <https://doi.org/10.1016/0304-3975(77)90044-5> | Cited only (no local copy) | PCF, denotational semantics, and computational adequacy |
| [Winskel] | Glynn Winskel | *The Formal Semantics of Programming Languages: An Introduction* (MIT Press, 1993) | <https://mitpress.mit.edu/9780262231695/the-formal-semantics-of-programming-languages/> | Cited only (no local copy) | Operational and denotational semantics, domains, and fixed points |
| [Girard-LL] | Jean-Yves Girard | "Linear logic" (Theoretical Computer Science 50 (1987), 1–101) | <https://doi.org/10.1016/0304-3975(87)90045-4> | Cited only (no local copy) | Linear logic, cut elimination, and translation from intuitionistic logic |
| [Hoare] | C. A. R. Hoare | "An axiomatic basis for computer programming" (Communications of the ACM 12 (1969), 576–580, 583) | <https://doi.org/10.1145/363235.363259> | Cited only (no local copy) | Axiomatic program verification and Hoare triples |
| [Cook] | Stephen A. Cook | "Soundness and Completeness of an Axiom System for Program Verification" (SIAM Journal on Computing 7 (1978), 70–90) | <https://doi.org/10.1137/0207005> | Cited only (no local copy) | Relative completeness of Hoare logic |
| [ORY] | Peter W. O’Hearn, John C. Reynolds, and Hongseok Yang | "Local Reasoning about Programs that Alter Data Structures" (Computer Science Logic (2001), 1–19) | <https://doi.org/10.1007/3-540-44802-0_1> | Cited only (no local copy) | Local reasoning and the frame rule |
| [Reynolds-SL] | John C. Reynolds | "Separation logic: A logic for shared mutable data structures" (Proceedings of LICS (2002), 55–74) | <https://doi.org/10.1109/LICS.2002.1029817> | Cited only (no local copy) | Separation logic and heap semantics |
| [Kozen-Mu] | Dexter Kozen | "Results on the propositional μ-calculus" (Theoretical Computer Science 27 (1983), 333–354) | <https://doi.org/10.1016/0304-3975(82)90125-6> | Cited only (no local copy) | Modal fixed-point logic |
| [VW] | Moshe Y. Vardi and Pierre Wolper | "An Automata-Theoretic Approach to Automatic Program Verification (Preliminary Report)" (Proceedings of LICS (1986), 332–344) | <https://lics.siglog.org/1986/VardiWolper-AnAutomataTheoretic.html> | Conference archive | Büchi automata and LTL model checking |
| [BK-Model] | Christel Baier and Joost-Pieter Katoen | *Principles of Model Checking* (MIT Press, 2008) | <https://mitpress.mit.edu/9780262026499/principles-of-model-checking/> | Cited only (no local copy) | Temporal logics and finite-state model-checking algorithms |

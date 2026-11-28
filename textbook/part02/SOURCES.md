# Part II — Category Theory and Universal Constructions: Reference Sources

The notes in `notes/parts/02-category-theory/` are original self-contained expositions; the table below records the consulted editions and official sources used strictly as section- and item-level reading pointers. Any local PDFs listed below are gitignored personal reading copies and are never distributed with this repository.

## References

| Ref | Author(s) | Title & Edition | Official Source | License / Access | Scope Used |
| --- | --- | --- | --- | --- | --- |
| [Riehl] | Emily Riehl | *Category Theory in Context*, 2nd ed. (adapted from 1st ed., Dover Publications, 2016; PDF created 2026-08-31) | <https://emilyriehl.github.io/files/context.pdf> | Copyrighted (no reuse license stated); personal copy only (no redistribution) | Core Chs. 1–5; Ext. Notes 1–5 (categories, functors, naturality, Yoneda, limits/colimits, adjunctions, monads, Kan extensions) |
| [Mathlib] | The Mathlib Community | *Mathlib4* (Lean 4 mathematical library, `CategoryTheory` modules) | Local repository Lean toolchain (`lean-toolchain`); cited by module name | Open-source Lean library (cited by module name, no local PDF) | Core Ch. 6 (formalized categories, functors, natural transformations, limits, and adjunctions in Lean 4) |
| [DP] | B. A. Davey and H. A. Priestley | *Introduction to Lattices and Order*, 2nd ed. (Cambridge University Press; DOI 10.1017/CBO9780511809088) | <https://www.cambridge.org/core/books/abs/introduction-to-lattices-and-order/contents/90F17D1839BDC5272FA22468DAE5C14A> | Commercial (cited only, no local copy) | Ext. Note 6 (Chs. 1–2, 4, 7–8, 10: preorders, lattices, Galois connections, CPOs, fixpoints, maximality) |
| [BS] | Stanley N. Burris and H. P. Sankappanavar | *A Course in Universal Algebra* (The Millennium Edition, 2012 update of 1981 Springer GTM ed.; ISBN 978-0-9880552-0-9) | <https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf> (landing page <https://www.math.uwaterloo.ca/~snburris/htdocs/ualg.html>) | Free non-commercial educational PDF (authors' permission) | Ext. Note 6 (Ch. I §§1, 3–5, Preliminaries: lattices, closure systems, Zorn's lemma) |
| [EGNO] | Pavel Etingof, Shlomo Gelaki, Dmitri Nikshych, and Victor Ostrik | *Tensor Categories* (American Mathematical Society, 2015) | Publisher (AMS) | Commercial (cited only, no local copy) | Ext. Note 7 (monoidal, braided, fusion, and modular tensor categories) |
| [BK] | Bojko Bakalov and Alexander Kirillov Jr. | *Lectures on Tensor Categories and Modular Functors* (American Mathematical Society) | Publisher (AMS) | Commercial (cited only, no local copy) | Ext. Note 7 (tensor categories, modular functors, Verlinde formula) |
| [Kock] | Joachim Kock | *Frobenius Algebras and 2D Topological Quantum Field Theories* (Cambridge University Press, 2003) | Publisher (Cambridge) | Commercial (cited only, no local copy) | Ext. Note 7 (2D TQFTs, oriented 2-bordisms, commutative Frobenius algebras) |
| [Lurie] | Jacob Lurie | *On the Classification of Topological Field Theories* (2009) | Cited monograph | Cited only (no local copy) | Ext. Note 7 (extended TQFTs and the cobordism hypothesis) |

## Extended Note 8: Derived Categories, Model Categories, Infinity-Categories, and Homotopy Type Theory

| Ref | Author(s) | Title & Edition | Official Source | License / Access | Scope Used |
| --- | --- | --- | --- | --- | --- |
| [Weibel] | Charles A. Weibel | *An Introduction to Homological Algebra* (Cambridge University Press, 1994) | <https://doi.org/10.1017/CBO9781139644136> | Cited only (no local copy) | Chapter 10: triangulated and derived categories |
| [Spaltenstein] | Nicolas Spaltenstein | "Resolutions of unbounded complexes" (Compositio Mathematica 65 (1988), 121–154) | <https://www.numdam.org/item/CM_1988__65_2_121_0/> | Free archive | K-injective, K-projective, and K-flat resolutions |
| [Quillen] | Daniel G. Quillen | *Homotopical Algebra* (Lecture Notes in Mathematics 43, Springer, 1967) | <https://doi.org/10.1007/BFb0097438> | Cited only (no local copy) | Model category axioms and homotopy categories |
| [DS] | William G. Dwyer and Jan Spaliński | "Homotopy Theories and Model Categories" (Handbook of Algebraic Topology (1995), 73–126) | <https://doi.org/10.1016/B978-044481779-2/50003-1> | Cited only (no local copy) | Model categorical Whitehead theorem and Ken Brown’s lemma |
| [Joyal] | André Joyal | "Quasi-categories and Kan complexes" (Journal of Pure and Applied Algebra 175 (2002), 207–222) | <https://doi.org/10.1016/S0022-4049(02)00135-4> | Cited only (no local copy) | Quasicategories, equivalences, and Kan complexes |
| [Lurie-HTT] | Jacob Lurie | *Higher Topos Theory* (Princeton University Press, 2009) | <https://doi.org/10.1515/9781400830558> | Cited only (no local copy) | Straightening and unstraightening |
| [RV] | Emily Riehl and Dominic Verity | *Elements of ∞-Category Theory* (Cambridge University Press, 2022) | <https://doi.org/10.1017/9781108936880> | Cited only (no local copy) | Homotopy categories and ∞-categorical foundations |
| [Hedberg] | Michael Hedberg | "A coherence theorem for Martin-Löf’s type theory" (Journal of Functional Programming 8 (1998), 413–436) | <https://doi.org/10.1017/S0956796898003153> | Cited only (no local copy) | Decidable equality implies uniqueness of identity proofs |
| [HoTT] | The Univalent Foundations Program | *Homotopy Type Theory: Univalent Foundations of Mathematics* (Institute for Advanced Study, 2013) | <https://homotopytypetheory.org/book/> | Free author edition | Univalence, higher inductive types, and the fundamental group of the circle |
| [Rijke] | Egbert Rijke | *Introduction to Homotopy Type Theory* (Cambridge University Press, 2025) | <https://doi.org/10.1017/9781108933568> | Cited only (no local copy) | Identity types, univalence, and encode–decode |

## Local Reading Copies (Gitignored)

| Filename | Bytes | SHA-256 |
| --- | ---: | --- |
| `Category Theory in Context.pdf` | 1948866 | `e4779f34ff0432508f1105912f39a84af3c64799b969507325c80e27c2d994dd` |

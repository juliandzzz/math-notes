# Part V — Topology and Homological Algebra: Reference Sources

The notes in `notes/parts/05-topology-homology/` are original self-contained expositions; the table below records the consulted editions and official sources used as chapter- and section-level reading pointers. Any local PDFs listed below are gitignored personal reading copies and are never distributed with this repository.

## References

| Ref | Author(s) | Title & Edition | Official Source | License / Access | Scope Used |
| --- | --- | --- | --- | --- | --- |
| [Hatcher] | Allen Hatcher | *Algebraic Topology* (Cambridge University Press, 2002; ISBN 0-521-79540-0; electronic version 2022-10-26) | <https://pi.math.cornell.edu/~hatcher/AT/AT.pdf> (landing page <https://pi.math.cornell.edu/~hatcher/AT/ATpage.html>) | Copyrighted; free author PDF for personal use (no commercial redistribution) | Core Chs. 3–4; Ext. Notes 1, 4 (fundamental group, van Kampen, covering spaces, singular homology/cohomology, cup product, higher homotopy groups) |
| [Stacks] | The Stacks Project Authors | *Homological Algebra* (Stacks Project tag `00ZU`; PDF 2026-07-14) and *Derived Categories* (Ch. 13) | <https://stacks.math.columbia.edu/download/homology.pdf> | GFDL / free online | Core Ch. 5; Ext. Notes 3, 4 (additive/abelian categories, complexes, homotopy, injectives/projectives, delta-functors, spectral sequences, localization and derived categories) |
| [18.102] | Christoph Kehle | *Introduction to Functional Analysis: Lecture Notes for 18.102* (MIT, Spring 2025; May 2025) | <https://math.mit.edu/~kehle/files/Introduction_to_functional_analysis_18_102.pdf> | Copyrighted course notes (free to read; personal copy only) | Core Ch. 1 (§1.4 metric spaces, §1.5 Baire category theorem); also cached here for Part VI |
| [18.901] | Arpon Raksit | *18.901, Fall 2024 — Lecture Notes* (MIT, rev. 2024-12-06) | <https://www.arponr.com/files/f24-18.901/notes.pdf> | Free online (terms not stated); personal copy in `../part04/` | Core Ch. 1 (L1–L11: metric topology, open sets, continuity, subspaces/products/quotients, connectedness, separation, compactness, Urysohn) |
| [Morris] | Sidney A. Morris | *Topology Without Tears* (Version of August 6, 2024) | <https://www.topologywithouttears.net/topbook.pdf> | All rights reserved; free personal download in `../part04/` (no redistribution) | Core Ch. 1 (Ch. 10: separation axioms, Urysohn's lemma, shrinking) |
| [Mathlib] | The Mathlib Community | *Mathlib4* (Lean 4 mathematical library: algebraic/topological hierarchy and `Mathlib.Condensed`) | Local repository Lean toolchain (`lean-toolchain`); cited by module name | Open-source Lean library (cited by module name, no local PDF) | Ext. Note 2 (algebraic/topological type-class hierarchy); Ext. Note 5 (`Mathlib.Condensed.Equivalence`, `Mathlib.Condensed.Explicit`, `Mathlib.Condensed.Light.Epi`) |
| [CS-Cond] | Dustin Clausen and Peter Scholze | *Lectures on Condensed Mathematics* (2019) | Cited lecture notes | Cited only (no local copy) | Ext. Note 5 (Lectures I–IX: condensed sets/modules, profinite and light sites, solid modules) |
| [CS-AnGeo] | Dustin Clausen and Peter Scholze | *Lectures on Analytic Geometry* (2019–2020) | Cited lecture notes | Cited only (no local copy) | Ext. Note 5 (liquid vector spaces and analytic geometry) |
| [Etingof-RT] | Pavel Etingof, Oleg Golberg, Sebastian Hensel, Tiankai Liu, Alex Schwendner, Dmitry Vaintrob, and Elena Yudovina; historical interludes by Slava Gerovitch | *Introduction to Representation Theory*, Student Mathematical Library Vol. 59 (American Mathematical Society, 2011) | <https://math.mit.edu/~etingof/representationtheorybook.pdf> | Copyrighted (AMS 2011); free author PDF, personal copy only (no redistribution) | Local copy retained from prior organization; used by Part IV Core Ch. 6 |
| [Etingof-Lie] | Pavel Etingof | *18.745: Lie Groups and Lie Algebras, I* (MIT lecture notes, 2021-05-20) | <https://math.mit.edu/~etingof/lnlg.pdf> | Copyrighted course notes (free to read; personal copy only) | Local copy retained from prior organization; used by Part IX |

## Extended Note 6: Topological K-Theory, Cobordism, and Differential Cohomology

| Ref | Author(s) | Title & Edition | Official Source | License / Access | Scope Used |
| --- | --- | --- | --- | --- | --- |
| [Hatcher-VBKT] | Allen Hatcher | *Vector Bundles and K-Theory* (Version 2.2, 2017) | <https://pi.math.cornell.edu/~hatcher/VBKT/VBpage.html> | Free author notes | Vector bundles, clutching, topological K-theory, and Bott periodicity |
| [Bott] | Raoul Bott | "The Stable Homotopy of the Classical Groups" (Annals of Mathematics 70 (1959), 313–337) | <https://doi.org/10.2307/1970106> | Cited only (no local copy) | Original periodicity theorem |
| [AH] | Michael F. Atiyah and Friedrich Hirzebruch | "Vector bundles and homogeneous spaces" (Proceedings of Symposia in Pure Mathematics 3 (1961), 7–38) | <https://doi.org/10.1090/pspum/003/0139181> | Cited only (no local copy) | Atiyah–Hirzebruch spectral sequence and the Chern character |
| [TKNN] | David J. Thouless, Mahito Kohmoto, M. Peter Nightingale, and Marcel den Nijs | "Quantized Hall Conductance in a Two-Dimensional Periodic Potential" (Physical Review Letters 49 (1982), 405--408) | <https://doi.org/10.1103/PhysRevLett.49.405> | Cited only (no local copy) | Quantized Hall response from filled Bloch bands |
| [Hayashi-BE] | Shin Hayashi | "Bulk-edge correspondence and the cobordism invariance of the index" (Reviews in Mathematical Physics 29 (2017), 1750033) | <https://arxiv.org/abs/1611.08073v2> | Open preprint (no local copy) | Theorem 4.7 in v2: Chern number and half-space spectral flow |
| [Kitaev] | Alexei Kitaev | "Periodic table for topological insulators and superconductors" (AIP Conference Proceedings 1134 (2009), 22–30) | <https://doi.org/10.1063/1.3149495> | Cited only (no local copy) | Free-fermion phases and real and complex K-theory periodicity |
| [Stong] | Robert E. Stong | *Notes on Cobordism Theory* (Princeton University Press and University of Tokyo Press, 1968) | [Publisher reprint](https://press.princeton.edu/books/paperback/9780691622217/notes-on-cobordism-theory) | Cited only (no local copy) | Thom spectra and the Pontryagin–Thom construction |
| [KT-Pin] | Robion C. Kirby and Laurence R. Taylor | "Pin structures on low-dimensional manifolds" (Geometry of Low-Dimensional Manifolds, vol. 2 (1990), 177–242) | <https://doi.org/10.1017/CBO9780511629341.015> | Cited only (no local copy) | Pin obstructions and Spin/Pin bordism |
| [Dai-Freed] | Xianzhe Dai and Daniel S. Freed | "η-invariants and determinant lines" (Journal of Mathematical Physics 35 (1994), 5155–5194) | <https://doi.org/10.1063/1.530747> | Cited only (no local copy) | Exponentiated eta invariants, determinant lines, and anomalies |
| [Freed-Hopkins] | Daniel S. Freed and Michael J. Hopkins | "Reflection positivity and invertible topological phases" (Geometry & Topology 25 (2021), 1165–1330) | <https://doi.org/10.2140/gt.2021.25.1165> | Cited only (no local copy) | Anderson duality and reflection-positive invertible phases |
| [Cheeger-Simons] | Jeff Cheeger and James Simons | "Differential characters and geometric invariants" (Lecture Notes in Mathematics 1167 (1985), 50–80) | <https://doi.org/10.1007/BFb0075216> | Cited only (no local copy) | Differential characters, curvature, and characteristic class |
| [Hopkins-Singer] | Michael J. Hopkins and Isadore M. Singer | "Quadratic functions in geometry, topology, and M-theory" (Journal of Differential Geometry 70 (2005), 329–452) | <https://doi.org/10.4310/jdg/1143642908> | Cited only (no local copy) | Differential cohomology and differential refinements |
| [Murray-Gerbes] | Michael K. Murray | "Bundle gerbes" (Journal of the London Mathematical Society 54 (1996), 403–416) | <https://doi.org/10.1112/jlms/54.2.403> | Cited only (no local copy) | Bundle gerbes and higher gauge fields |

## Local Reading Copies (Gitignored)

| Filename | Bytes | SHA-256 |
| --- | ---: | --- |
| `Etingof-Introduction-to-Representation-Theory.pdf` | 1010503 | `6ecd809a32ec277a72785868ad1adc9e4cd2ee7d361a9a84fa40af34f56464cf` |
| `Etingof-Lie-Groups-and-Lie-Algebras-I.pdf` | 1510934 | `80389a10d1f86b375c3e119fe30bb8a8273c46fd2e22dcfdaca1c0acf2f2802e` |
| `Hatcher-Algebraic-Topology.pdf` | 8121741 | `bebb3032bf9021b956da3bd070eb6c67dc662cf849be9cdf6679f677560e5618` |
| `MIT-18.102-Functional-Analysis.pdf` | 841691 | `a1ec1ae997c6150e00c8d3370a025b528cefc044ac0dba5ada10017cab2b9935` |
| `Stacks-Project-Homological-Algebra.pdf` | 739264 | `f3d73df1c27a6d88f9e4dd0f01697b3dd8553b88e3ea078539a9b512dc4d9576` |

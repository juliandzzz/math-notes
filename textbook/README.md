# Textbook References & Provenance

This directory is the single bibliographic provenance registry for all sixteen Parts of *Mathematics Notes*. It records the books, monographs, lecture notes, and papers consulted for each Part so every edition and section citation can be traced and retrieved.

- **Provenance records (`part01..16/SOURCES.md`)** — tracked by Git in a single uniform format.
- **Local reading copies (`textbook/**/*.pdf`)** — personal copies kept on disk and excluded by `.gitignore`. They are never distributed with this repository and are not required to build the book or verify Lean.

Every Part also includes a printed and web-rendered `References and provenance` section (`notes/parts/<NN-slug>/references.typ`) synchronized with its `SOURCES.md` record.

## Index by Part

| Part | Provenance record | Primary references |
| --- | --- | --- |
| I — Foundations of Mathematics | [`part01/SOURCES.md`](part01/SOURCES.md) | Avigad (*MLC*, *LAMR*); *Theorem Proving in Lean 4* (*TPIL*) |
| II — Category Theory and Universal Constructions | [`part02/SOURCES.md`](part02/SOURCES.md) | Riehl (*Category Theory in Context*); Mac Lane; Borceux; Davey–Priestley; Lurie; Gelfand–Manin; the HoTT Book |
| III — Computability and Type Theory | [`part03/SOURCES.md`](part03/SOURCES.md) | Avigad (*MLC*, *LAMR*); *TPIL*; Sipser / Rogers / Pierce; Winskel; Girard; Baier–Katoen |
| IV — Algebra and Representation Theory | [`part04/SOURCES.md`](part04/SOURCES.md) | Judson; Axler; Conrad; Burris–Sankappanavar; Kac / Fulton–Harris / Majid; Helgason; Kac on Lie superalgebras |
| V — Topology and Homological Algebra | [`part05/SOURCES.md`](part05/SOURCES.md) | Hatcher; Stacks Project (*Homological Algebra*); Raksit (MIT 18.901); Morris; Etingof; Atiyah; Stong; Cheeger–Simons |
| VI — Real Analysis, Measure Theory, and Functional Analysis | [`part06/SOURCES.md`](part06/SOURCES.md) | Rock; Axler (*MIRA*); Tao; Reed–Simon; Bratteli–Robinson; Takesaki; Blackadar; Connes; Kato; Yafaev |
| VII — Complex and Harmonic Analysis | [`part07/SOURCES.md`](part07/SOURCES.md) | M. E. Taylor; Orloff (MIT 18.04); Stroock (MIT 18.103); Melrose (MIT 18.155); Hörmander; Zworski; Hörmander on several complex variables; Demailly |
| VIII — Differential Equations and Dynamics | [`part08/SOURCES.md`](part08/SOURCES.md) | Coddington–Levinson; Teschl; Evans; Pazy; Taylor; Tao; Peskin–Schroeder / Folland / Hairer; Streater–Wightman; Haag; Majda–Bertozzi |
| IX — Geometry and Lie Theory | [`part09/SOURCES.md`](part09/SOURCES.md) | Lee (*Smooth* & *Riemannian Manifolds*); Bott–Tu; do Carmo; Lawson–Michelsohn; Marsden–Ratiu; Arnold; Wald / Carroll; Costello–Gwilliam; McDuff–Salamon; Wald |
| X — Number Theory and Arithmetic Geometry | [`part10/SOURCES.md`](part10/SOURCES.md) | Stacks Project; Vakil (*The Rising Sea*); Milne (*ANT*); Silverman; Iwaniec–Kowalski; Hartshorne; Tate; Deligne |
| XI — Probability and Statistics | [`part11/SOURCES.md`](part11/SOURCES.md) | MIT OCW (18.05, 18.175, 18.642); Dembo–Zeitouni; Da Prato–Zabczyk; Vershynin; Amari; Baxter / Cardy; Nualart; Lawler; Hairer; Nica–Speicher |
| XII — Discrete Mathematics | [`part12/SOURCES.md`](part12/SOURCES.md) | Keller–Trotter; Diestel; Burris–Sankappanavar; Tao–Vu; Bollobás; Lovász; Herlihy–Shavit; Lynch |
| XIII — Numerical Analysis and Scientific Computing | [`part13/SOURCES.md`](part13/SOURCES.md) | Higham; Trefethen–Bau; Saad; Trefethen; LeVeque; Ern–Guermond; Hairer–Lubich–Wanner; Robert–Casella; Pavliotis–Stuart |
| XIV — Optimization and Optimal Control | [`part14/SOURCES.md`](part14/SOURCES.md) | Boyd–Vandenberghe; Nesterov; Nemirovski–Yudin; Bertsimas–Tsitsiklis; Bertsekas; Fleming–Soner; Yong–Zhou |
| XV — Asymptotic Methods and Perturbation Theory | [`part15/SOURCES.md`](part15/SOURCES.md) | Bender–Orszag; Holmes; Kevorkian–Cole; Olver; Wong; DLMF; Hinch; Sanders–Verhulst–Murdock |
| XVI — Theoretical Computer Science | [`part16/SOURCES.md`](part16/SOURCES.md) | Barak; Sipser; Arora–Barak; Katz–Lindell; Goldreich; Nielsen–Chuang; Vadhan; O'Donnell; Guruswami–Rudra–Sudan; Rao–Yehudayoff; Roughgarden; Micciancio–Goldwasser; Regev; Peikert; Watrous; Groth; Ben-Sasson et al.; Cesa-Bianchi–Lugosi |

## Standard `SOURCES.md` Schema

Every `partXX/SOURCES.md` uses the same layout:

1. `# Part <Roman> — <Title>: Reference Sources` and a brief provenance statement.
2. `## References` table (`Ref | Author(s) | Title & Edition | Official Source | License / Access | Scope Used`) matching the citation keys printed in the Part.
3. `## Local Reading Copies (Gitignored)` table (`Filename | Bytes | SHA-256`) whenever local ignored PDFs were consulted.

No source text or reference PDF is redistributed in this repository, and nothing in these records constitutes legal advice.

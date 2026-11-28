#import "/notes/common/template.typ": part-opening
#import "/notes/common/tables.typ": guide-table

#part-opening([Reading Map])

Extended A applies Core Chapters 4--6 to constant-coefficient operators on $T^n$
and $RR^n$, where Fourier modes diagonalize the Laplacian and yield explicit
$L^2$ and $H^s$ bounds. Extended B addresses two obstructions to that method:
nonintegrable singular kernels and $L^p$ bounds for $p!=2$. Extended C then replaces global constant-coefficient multipliers with
variable-coefficient pseudodifferential and Fourier integral calculi that track
regularity microlocally, and Extended D lifts Fourier duality to locally compact
abelian and compact groups. Extended E and @p7-note-scv-kahler (Extended F)
instead build on Core Chapters 1--3, extending one-variable complex analysis to
Riemann surfaces, several complex variables, $overline(partial)$ $L^2$ estimates,
and K#("\u{00E4}")hler geometry. No Core proof depends on an Extended Note; major
cited results such as Calder#("\u{00F3}")n--Zygmund $L^p$ bounds and the symbolic and
propagation theorems of microlocal calculus are stated under explicit hypotheses.

#guide-table((
  ([Extended A. Spectral theory and PDE], [Melrose, #("\u{00A7}")16; Stroock, lecture 16], [Laplacian on the torus, heat and Poisson semigroups, elliptic regularity heuristic]),
  ([Extended B. Singular integrals], [Stroock, lectures 20--24], [Hilbert transform as multiplier; precise statements of the cited Calder#("\u{00F3}")n--Zygmund bounds]),
  ([Extended C. Pseudodifferential and Fourier integral operators], [H#("\u{00F6}")rmander, *Analysis of Linear Partial Differential Operators* III (2nd ed.), Chs. XVIII--XIX; IV (2nd ed.), Chs. XXV--XXVI; Vol. I, #("\u{00A7}")7.7; Taylor, *Pseudodifferential Operators and Nonlinear PDE*, Chs. 1--3; Zworski, *Semiclassical Analysis*, Chs. 4--5], [Symbol calculus, parametrices, wavefront sets, propagation, and the semiclassical calculus]),
  ([Extended D. Abstract harmonic analysis], [Folland, *A Course in Abstract Harmonic Analysis*, Chs. 4--5; Deitmar--Echterhoff, Chs. 3--7], [Haar measure, Pontryagin duality on LCA groups, finite Plancherel/Parseval, and the Peter--Weyl theorem on compact groups]),
  ([Extended E. Riemann surfaces and uniformization], [Forster, *Lectures on Riemann Surfaces*; Miranda, *Algebraic Curves and Riemann Surfaces*; Ahlfors, *Conformal Invariants*, Ch. 10], [Complex atlases, local ramification, Riemann--Hurwitz, Riemann--Roch, Koebe--Poincar#("\u{00E9}") uniformization, and Hurwitz's $84(g - 1)$ automorphism bound]),
  ([Extended F. Several Complex Variables, Hormander L2 Estimates, and Kahler Geometry], [H#("\u{00F6}")rmander; Demailly; Huybrechts], [Hartogs extension, weighted $L^2$ estimates, Dolbeault theory, and Calabi--Yau metrics]),
),
  columns: (1.1fr, 2.0fr, 2.1fr),
  header: ([*Extended Note*], [*Principal references*], [*Developed here*]),
  size: 8.5pt,
  ragged: true,
)

#import "/notes/common/template.typ": part-opening, remark
#import "/notes/common/tables.typ": guide-table

#part-opening([Reading Map]) <cha-sec-reading-map>

Complex differentiability on an open subset of $CC$ forces local power-series
expansions, isolated zeros except on components where the function is identically zero,
and boundary-determined interior values on closed disks in the domain (Chapters 1--3).
Harmonic analysis works under weaker real hypotheses---$L^1$, $L^2$, continuity, or
tempered-distribution growth---where convergence mode and frequency decay replace
holomorphicity as the control on regularity (Chapters 4--6).

#guide-table((
  ([1. Holomorphic functions], [Taylor, *Introduction to Complex Analysis*, Ch. 2; Orloff, MIT 18.04 lectures 3--6], [Complex differentiability, CR equations, Goursat's triangle argument, local power series, identity theorem]),
  ([2. Cauchy and residues], [Taylor, Chs. 2, 4; Orloff, MIT 18.04 lectures 8--12, 17--22, 30--33], [Cauchy formula, Laurent classification, residue theorem, maximum modulus, Rouch#("\u{00E9}")]),
  ([3. Conformal and harmonic], [Taylor, Chs. 2, 5], [M#("\u{00F6}")bius maps, disk Poisson formula, a compactness proof sketch for Montel]),
  ([4. Fourier series], [Stroock, MIT RES.18-015 lectures 1--5], [Orthogonality, Dirichlet and Fej#("\u{00E9}")r kernels, Fej#("\u{00E9}")r convergence, an explicit coefficient calculation]),
  ([5. Fourier transform], [Stroock, lectures 6, 8, 16; Melrose, MIT 18.155 #("\u{00A7}")9], [Convolution and approximate identities, $L^2$ density by truncation and mollification, Gaussian transform, Schwartz inversion and Plancherel proofs]),
  ([6. Distributions and Sobolev], [Stroock, lectures 13--16; Melrose, #("\u{00A7}")#("\u{00A7}")6--11], [Schwartz space, tempered distributions, derivative/multiplier rules, introductory $H^s$]),
),
  columns: (1.1fr, 2.0fr, 2.1fr),
  header: ([*Chapter*], [*Verified source sections*], [*Developed here*]),
  size: 8.5pt,
  ragged: true,
)

#heading(level: 2, numbering: none, outlined: false)[How the subjects fit together]

Holomorphicity on a disk yields Cauchy's integral formula, which simultaneously
expands a function into its local Taylor series and extracts Laurent coefficients
and residues from boundary integrals. On $RR/ZZ$ and $RR^n$, the Fourier
transform converts convolution and constant-coefficient differentiation into
multiplication by symbols, reducing $L^2$ operator bounds to bounded multipliers
and $H^s$ regularity to weighted $L^2$ frequency decay. Harmonic functions link
the two halves: real and imaginary parts of holomorphic functions satisfy
$Delta u=0$, and the disk Poisson kernel arises both from Cauchy's formula and
as the Fourier multiplier $r^|k|$ that damps high-frequency boundary modes.

#heading(level: 2, numbering: none, outlined: false)[Proof and provenance conventions]

The Core proves Cauchy's integral formula, the residue theorem, Fej#("\u{00E9}")r's theorem,
$L^2$ Parseval, Schwartz Fourier inversion, and the $L^2$ Plancherel extension
via density of $S(RR^n)$ in $L^2(RR^n)$. Riemann mapping, Dirichlet pointwise convergence, and the $L^1$ Fourier inversion
criterion are cited under explicit hypotheses rather than proved here. A `#proof` block is
complete under its stated hypotheses, `#proof-sketch` marks omitted steps, and
`#reference-note` records a result cited rather than reproved. The source inventory,
access details, license records, and chapter-to-source map are in
`textbook/part07/SOURCES.md`; all displayed proofs,
examples, exercises, and solutions are written for this module.

#remark("A short route")[
  Chapters 1--3 and Chapters 4--6 form two independent dependency chains: no
  proof in Chapters 4--6 invokes a complex-variable theorem from Chapters 1--3.
]

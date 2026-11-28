#import "/notes/common/template.typ": part-opening, remark

#part-opening([Reading Map]) <de-sec-reading-map>

Part VIII treats finite- and infinite-dimensional differential equations around
five recurring criteria: existence (local versus global in time), uniqueness
within a stated solution class, quantitative continuous dependence in an
explicit norm, long-time qualitative behavior, and the regularity threshold at
which classical derivatives fail and weak or generalized formulations are
required.

#heading(level: 2, numbering: none, outlined: false)[Core route]

The four Core chapters form one route:

#table(
  columns: (0.7fr, 2.2fr, 2.5fr),
  inset: 4.5pt,
  align: (left, left, left),
  table.header([*Chapter*], [*Subject*], [*Developed here*]),
  [1], [Initial-value problems and the ODE toolkit],
    [Peano and Picard--Lindel#("\u{00F6}")f existence, Picard iteration, Gr#("\u{00F6}")nwall estimates, continuation, smooth dependence on initial data and parameters, variational equations, smooth local flows, linear systems and the matrix exponential, phase portraits, Lyapunov stability and invariant sets],
  [2], [Flows, bifurcations, and Hamiltonian motion],
    [Local flows, equilibria and periodic orbits, linearization, saddle-node and pitchfork bifurcations, Poincar#("\u{00E9}")--Bendixson, Hamiltonian systems],
  [3], [Variational Calculus and Optimal Control],
    [Admissible curves and functionals, the first variation, Euler--Lagrange equations, endpoint and integral constraints, mechanics and a first optimal-control example],
  [4], [Partial Differential Equations],
    [Characteristics and transport, the heat, wave and Laplace equations, initial and boundary conditions, Fourier separation, distributions, weak solutions and Sobolev spaces, and introductory elliptic and parabolic existence and regularity],
)

Chapter 4 builds directly on Chapters 1--2 and on the distributional and Fourier
vocabulary of Part VII. Characteristic curves reduce first-order PDEs to the
ODE flows of Chapters 1--2, while Fourier eigenbases extend constant-coefficient
linear systems to infinite-dimensional boundary-value problems. When classical
derivatives break down, Sobolev spaces and energy estimates replace pointwise
differentiation. Unlike finite-dimensional ODEs, infinite-dimensional PDE
problems carry inequivalent norms and boundary conditions that alter both
uniqueness and well-posedness.

The variational chapter deliberately stops at the elementary Pontryagin
principle. The full optimal-control theory --- convex duality, the maximum
principle under general hypotheses, dynamic programming and the Hamilton--Jacobi
equation --- is Part XIV, which cross-references this chapter's examples.

#heading(level: 2, numbering: none, outlined: false)[Analytic toolkit]

Unless stated otherwise, $RR^n$ carries its Euclidean norm and all
finite-dimensional norms are equivalent. A map $f$ is *locally Lipschitz* if
each point has a neighborhood on which $norm(f(x)-f(y)) <= L norm(x-y)$ for some
finite $L$. For an interval $I$, $C^(k)(I)$ denotes functions with continuous
derivatives through order $k$; the matrix exponential is $e^(t A)$. For a vector
field $F$, $D F(a)$ is its derivative matrix and $A^T$ its transpose.

For the PDE chapter, $Omega subset RR^n$ is open, $C_c^(infinity)(Omega)$ denotes
smooth compactly supported functions, $cal(D)'(Omega)$ distributions, and
$H^(s)(RR^n)$, $H_0^1(Omega)$ Sobolev spaces. Weak derivatives are taken in the
distributional sense; $G(x,y)$ is a Green function or fundamental solution,
$S(t)$ an evolution semigroup, and $cal(F)$, $hat(u)$ the Fourier transform.
Because norms on infinite-dimensional function spaces ($L^2$, $H^1$, $L^infinity$,
$H^(-1)$) are not equivalent, every PDE well-posedness statement names both the
data space and the controlled solution norm.

#heading(level: 2, numbering: none, outlined: false)[Solution classes and proof scope]

Existence, uniqueness, and continuous dependence hold only relative to a
specified solution class and norm. Part VIII distinguishes: (i) a *classical*
solution, whose derivatives exist pointwise and are continuous to the order used
in the equation; (ii) a *weak* solution, which satisfies an integral identity
against test functions in a stated Sobolev or energy space; and (iii) a
*generalized* solution, an umbrella term whose precise notion (distributional,
mild, entropy, or viscosity) must be named together with its data and boundary
interpretation.

#remark("Proof scope")[
  Elementary contraction, energy, and variational arguments are given in the
  text. Full proofs of Peano existence, the general Poincar#("\u{00E9}")--Bendixson theorem,
  invariant-manifold and bifurcation theorems, Sobolev trace theory, abstract
  generation theorems, elliptic/parabolic regularity, and dispersive estimates
  are cited with the hypotheses actually used rather than rebuilt. Distributional
  identities, Green's formula calculations, semigroup examples, and elementary
  energy inequalities are derived where possible; weak existence and uniqueness
  for the homogeneous Dirichlet Poisson and heat equations are proved from
  Poincar#("\u{00E9}"), Lax--Milgram, and a Galerkin energy argument, with Rellich
  compactness and the Hilbert-triple evolution theorem cited. A formal kernel or
  energy calculation alone is not an existence theorem. References for Part VIII
  are collected at the end of this Part.
]

#heading(level: 2, numbering: none, outlined: false)[Prerequisites]

This Part assumes single- and multivariable calculus, linear algebra, sequences
and compactness in $RR^n$, and basic integration. Local analytic prerequisites---
Gr#("\u{00F6}")nwall's inequality, weak-derivative notation, and the $L^2$/$H_0^1$ energy
estimates---are developed inside the chapters; Chapter 4 additionally uses the distributional and Fourier vocabulary of Part VII.
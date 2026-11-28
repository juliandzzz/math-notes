#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Monoidal, Braided, and Fusion Categories, Anyons, and TQFT <p2-note-monoidal-tqft>

In Core Chapters 1--5 of Part II, categories carried only one composition law. In quantum physics, topological phases of matter, and quantum field theory, systems can also be placed *side by side* (tensor product $times.o$) and exchanged in space (*braiding* $c_(X, Y)$). Formalizing these operations turns category theory into the exact algebraic language of anyons, generalized symmetries, and Atiyah--Segal Topological Quantum Field Theory (TQFT).

== Monoidal, Rigid, and Braided Categories <p2-mt-sec-monoidal>

#definition("Monoidal and braided monoidal category")[
  A *monoidal category* $(cal(C), times.o, bold(1), alpha, lambda, rho)$ consists of a category $cal(C)$, a bifunctor $times.o : cal(C) times cal(C) -> cal(C)$, a unit object $bold(1) in cal(C)$, and natural isomorphisms $alpha_(X, Y, Z) : (X times.o Y) times.o Z -> X times.o (Y times.o Z)$, $lambda_X : bold(1) times.o X -> X$, $rho_X : X times.o bold(1) -> X$ satisfying Mac Lane's *pentagon* and *triangle* coherence axioms (ensuring every formal diagram of associators and unitors commutes).
  + A *braiding* is a natural isomorphism $c_(X, Y) : X times.o Y -> Y times.o X$ satisfying the two *hexagon axioms*:
    $
      c_(X, Y times.o Z) = (id_Y times.o c_(X, Z)) compose (c_(X, Y) times.o id_Z), quad c_(X times.o Y, Z) = (c_(X, Z) times.o id_Y) compose (id_X times.o c_(Y, Z))
    $
    (written in strictified form suppressing $alpha$). It is *symmetric* if $c_(Y, X) compose c_(X, Y) = id_(X times.o Y)$.
  + An object $X$ has a *left dual* $X^*$ if there exist evaluation $"ev"_X : X^* times.o X -> bold(1)$ and coevaluation $"coev"_X : bold(1) -> X times.o X^*$ satisfying the *zig-zag identities* $(id_X times.o "ev"_X) compose ("coev"_X times.o id_X) = id_X$ and $("ev"_X times.o id_(X^*)) compose (id_(X^*) times.o "coev"_X) = id_(X^*)$ (again in strictified form). A category where every object has left and right duals is *rigid*. A *pivotal* structure is a monoidal natural isomorphism from the identity to the double-dual functor. It defines left and right traces, which agree in a *spherical* category, giving the quantum trace $"tr"_q(f) in "End"(bold(1))$ and quantum dimension $d_X := "tr"_q(id_X)$.
] <p2-mt-def-monoidal>

Even without symmetry, naturality and the hexagon axioms force every braiding to solve the topological braid relation---the categorical origin of the Yang--Baxter equation (#part-ref(<p8-note-integrable-systems>, [Part VIII, Extended Note 7])).

#proposition("Braided categories satisfy the Yang\u{2013}Baxter braid relation")[
  In any strict braided monoidal category $(cal(C), times.o, c)$, for all objects $X, Y, Z in cal(C)$,
  $
    (c_(Y, Z) times.o id_X) compose (id_Y times.o c_(X, Z)) compose (c_(X, Y) times.o id_Z) = (id_Z times.o c_(X, Y)) compose (c_(X, Z) times.o id_Y) compose (id_X times.o c_(Y, Z)).
  $
] <p2-mt-prop-ybe>

#proof[
  By the first hexagon axiom, $(id_Y times.o c_(X, Z)) compose (c_(X, Y) times.o id_Z) = c_(X, Y times.o Z)$. Composing on the left with $c_(Y, Z) times.o id_X$ and applying *naturality* of the braiding $c_(X, -)$ to the morphism $c_(Y, Z) : Y times.o Z -> Z times.o Y$ yields
  $
    (c_(Y, Z) times.o id_X) compose c_(X, Y times.o Z) = c_(X, Z times.o Y) compose (id_X times.o c_(Y, Z)).
  $
  Expanding $c_(X, Z times.o Y) = (id_Z times.o c_(X, Y)) compose (c_(X, Z) times.o id_Y)$ by the first hexagon axiom again produces the right-hand side.
]

== Fusion Categories, Modular Tensor Categories, and Verlinde's Formula <p2-mt-sec-fusion>

In $(2 + 1)$-dimensional bosonic topological orders with nondegenerate braiding, point-like excitations (*anyons*) fuse, braid with nontrivial phase or matrix statistics, and have topological spins $theta_a in U(1)$. Their fusion and braiding are described by a unitary modular tensor category.

#definition("Fusion category and Modular Tensor Category (MTC)")[
  A *fusion category* $cal(C)$ over $CC$ is a rigid semisimple $CC$-linear monoidal category with finitely many isomorphism classes of simple objects $"Irr"(cal(C)) = {a_0 = bold(1), a_1, dots, a_(r - 1)}$ and $"End"(bold(1)) tilde.equiv CC$. Fusion decomposes into nonnegative integer *fusion coefficients* $N_(a b)^c in NN$:
  $
    a times.o b tilde.equiv plus.o.big_(c in "Irr"(cal(C))) N_(a b)^c dot.c c.
  $
  A *ribbon fusion category* is a braided fusion category equipped with a natural *twist* isomorphism $theta_X : X -> X$ satisfying $theta_(X times.o Y) = c_(Y, X) compose c_(X, Y) compose (theta_X times.o theta_Y)$ and $theta_(X^*) = (theta_X)^*$, with $theta_(bold(1)) = id_(bold(1))$. Use the spherical structure induced by the ribbon twist. Define the unnormalized *$S$-matrix* $tilde(S)_(a b) := "tr"_q(c_(b, a) compose c_(a, b))$ (the Hopf-link invariant), the total quantum dimension $cal(D) := sqrt(sum_a d_a^2)$, and $S := tilde(S) / cal(D)$, $T := "diag"(theta_a)$. A ribbon fusion category is a *Modular Tensor Category* (MTC) if $S$ is invertible. In this case $S$ is symmetric and together with $T$ defines a projective representation of $"SL"(2, ZZ)$.
] <p2-mt-def-mtc>

For each simple object $a$, define the $r times r$ *fusion matrix* $(N_a)_b^c := N_(a b)^c$. In a braided fusion category, commutativity of $times.o$ forces the fusion matrices to commute ($N_a N_b = N_b N_a$), and in an MTC the $S$-matrix simultaneously diagonalizes *all* fusion matrices---yielding Erik Verlinde's celebrated formula.

#theorem("Verlinde's formula")[
  In a unitary Modular Tensor Category, the fusion-diagonalization identity makes the $x$-th column of $S$ a common eigenvector of the fusion matrices, with eigenvalue $S_(a x) / S_(0 x)$ for $N_a$ and $S_(0 x) = d_x / cal(D) > 0$. With this identity and unitarity of $S$, the fusion multiplicities are determined by
  $
    N_(a b)^c = sum_(x in "Irr"(cal(C))) frac(S_(a x) S_(b x) overline(S_(c x)), S_(0 x)).
  $
] <p2-mt-thm-verlinde>

#proof[
  The stated eigenvector identity gives $sum_c N_(a b)^c S_(c x) = (S_(a x) / S_(0 x)) S_(b x)$. Multiplying both sides by $overline(S_(d x))$ and summing over $x$, unitarity of $S$ ($sum_x S_(c x) overline(S_(d x)) = delta_(c, d)$) gives
  $
    N_(a b)^d = sum_c N_(a b)^c delta_(c, d) = sum_x frac(S_(a x) S_(b x) overline(S_(d x)), S_(0 x)).
  $
]

#example("Fibonacci and Ising anyon MTCs")[
  + *Fibonacci MTC:* Two simple objects ${bold(1), tau}$ with fusion rule $tau times.o tau = bold(1) plus.o tau$. The positive quantum dimension solves $d_tau^2 = 1 + d_tau$, giving the golden ratio $d_tau = phi = (1 + sqrt(5)) / 2$, $cal(D) = sqrt(1 + phi^2)$, and $S = cal(D)^(-1) mat(1, phi; phi, -1)$. Fibonacci braid representations are projectively dense on suitable fixed-charge fusion spaces. With a qubit encoding, braiding gives approximate universality for topological quantum computation.
  + *Ising MTC:* Three simple objects ${bold(1), psi, sigma}$ with $psi times.o psi = bold(1)$, $psi times.o sigma = sigma$, $sigma times.o sigma = bold(1) plus.o psi$, quantum dimensions $(1, 1, sqrt(2))$, and $cal(D) = 2$. Ising-type braiding occurs for Majorana zero modes and in the neutral sector of the proposed Moore--Read description at filling $nu = 5 / 2$.
] <p2-mt-ex-anyons>

== Atiyah--Segal TQFT and the 2D Frobenius Algebra Classification <p2-mt-sec-tqft>

#definition("Atiyah\u{2013}Segal Topological Quantum Field Theory")[
  Let $"Cob"_d$ be the symmetric monoidal category whose objects are closed oriented $(d - 1)$-manifolds (with disjoint union $union.sq$ as tensor product and $emptyset$ as unit). A morphism $Sigma : M_0 -> M_1$ is a compact oriented $d$-manifold with a specified identification of its boundary with $overline(M_0) union.sq M_1$, taken up to oriented diffeomorphism respecting the boundary identifications. Composition glues along these identifications. A *$d$-dimensional TQFT* over a field $k$ is a strong symmetric monoidal functor
  $
    Z : ("Cob"_d, union.sq, emptyset) -> ("Vect"_k, times.o, k).
  $
] <p2-mt-def-tqft>

Every closed oriented $d$-manifold $W$ defines a cobordism $emptyset -> emptyset$, and $Z(W) in "End"(k) = k$ is an oriented diffeomorphism invariant (the partition function). One can compute it by cutting $W$ along $(d - 1)$-manifolds and composing the linear maps of the pieces. In dimension $d = 2$, the oriented bordism category is generated by the two directions of the pair of pants, the two directions of the disk, cylinders, and the symmetry interchanging circles.

#theorem("Classification of 2D TQFTs as Commutative Frobenius Algebras")[
  The category of $2$-dimensional oriented TQFTs $Z : "Cob"_2 -> "Vect"_k$ and monoidal natural transformations is equivalent to the category of finite-dimensional *commutative Frobenius algebras* $(A, mu, eta, Delta, epsilon)$ over $k$. Such an algebra is a commutative unital associative algebra with a linear functional $epsilon : A -> k$ for which $beta(a, b) := epsilon(a b)$ is nondegenerate; $Delta$ is determined by this pairing. Morphisms preserve multiplication, unit, comultiplication, and counit.
] <p2-mt-thm-2d-tqft>

#proof[
  Given a 2D TQFT $Z$, set $A := Z(S^1)$. The cap ($emptyset -> S^1$), pair of pants ($S^1 union.sq S^1 -> S^1$), reversed cap ($S^1 -> emptyset$), and reversed pair of pants ($S^1 -> S^1 union.sq S^1$) define unit $eta : k -> A$, multiplication $mu : A times.o A -> A$, counit $epsilon : A -> k$, and comultiplication $Delta : A -> A times.o A$. Diffeomorphisms of surfaces enforce exact algebraic identities:
  + Associativity and unitality of $(A, mu, eta)$ follow from the two ways of gluing pairs of pants to obtain a $4$-punctured sphere and from capping a leg. Commutativity follows because there is an orientation-preserving diffeomorphism of the pair of pants that exchanges the two incoming circles and respects the outgoing parametrization.
  + The bent cylinder ($S^1 union.sq S^1 -> emptyset$ and $emptyset -> S^1 union.sq S^1$) gives a pairing $beta = epsilon compose mu : A times.o A -> k$ and copairing $gamma = Delta compose eta : k -> A times.o A$ satisfying the snake (zig-zag) identity $(beta times.o id_A) compose (id_A times.o gamma) = id_A$, which proves simultaneously that $A$ is *finite-dimensional* and $beta$ is *nondegenerate*!
  + The *Frobenius relation* $(id_A times.o mu) compose (Delta times.o id_A) = Delta compose mu = (mu times.o id_A) compose (id_A times.o Delta)$ holds because all three cobordisms represent the $4$-punctured sphere with two inputs and two outputs.
  Conversely, a commutative Frobenius algebra uniquely determines $Delta$ as the transpose of $mu$ under the pairings on $A$ and $A times.o A$. The generators-and-relations presentation of oriented $2$-bordisms then gives a well-defined symmetric monoidal functor (Abrams 1996; Kock [21]). Monoidal natural transformations are determined by their component on $S^1$, and naturality for the generators is precisely preservation of the four structure maps.
]

In higher dimensions, this paradigm generalizes dramatically:
- *3D TQFT and Chern--Simons:* A Modular Tensor Category produces a Reshetikhin--Turaev theory. In general the functor requires extra bordism data to account for the framing anomaly, for example Lagrangians on surfaces and weights on cobordisms; it descends to ordinary oriented bordisms when the anomaly is trivialized. For modular categories from appropriate quantum groups it gives the corresponding Chern--Simons invariants of $3$-manifolds and Wilson lines.
- *Cobordism Hypothesis (Baez--Dolan / Lurie):* Extending $"Cob"_d$ to an $(infinity, d)$-category of manifolds with corners (allowing cutting all the way down to points), a *fully extended* $d$-dimensional framed TQFT is completely determined by the single *fully dualizable* object $Z("pt")$ assigned to a point.
- *Anomaly Inflow and SPT Phases:* Invertible TQFTs send state spaces to lines and bordisms to isomorphisms. With specified symmetry and background structures they model Symmetry-Protected Topological (SPT) phases and can encode boundary 't Hooft anomalies by anomaly inflow.

#reference-note[
  Monoidal, braided, fusion, and modular tensor categories follow Etingof--Gelaki--Nikshych--Ostrik, *Tensor Categories* (AMS 2015) and Bakalov--Kirillov, *Lectures on Tensor Categories and Modular Functors*; 2D TQFTs follow Kock, *Frobenius Algebras and 2D Topological Quantum Field Theories* (Cambridge 2003); extended TQFTs follow Lurie, *On the Classification of Topological Field Theories* (2009).
]

== Exercises <p2-mt-sec-exercises>

#exercise("Genus-g partition function of a 2D TQFT")[
  In a 2D TQFT with commutative Frobenius algebra $A$ and handle operator $H := mu compose Delta : A -> A$, show that the partition function of a closed oriented surface $Sigma_g$ of genus $g$ equals $Z(Sigma_g) = epsilon(H^g(1)) = "tr"(H^(g - 1))$ for $g >= 1$. Compute $Z(Sigma_g)$ for $A = Z(CC[G])$, the center of the complex group algebra of a finite group $G$, with $epsilon(z)$ equal to the coefficient of the identity in $z$ divided by $|G|$ (untwisted finite-group gauge theory).
] <p2-mt-exer-genus-g>

#exercise("Verify Verlinde's formula for the Fibonacci MTC")[
  Using the Fibonacci $S$-matrix from @p2-mt-ex-anyons, verify directly that $sum_(x in {bold(1), tau}) S_(tau x)^2 overline(S_(tau x)) / S_(bold(1) x) = 1$ and $sum_x S_(tau x)^2 overline(S_(bold(1) x)) / S_(bold(1) x) = 1$, recovering $tau times.o tau = bold(1) plus.o tau$.
] <p2-mt-exer-fib-verlinde>

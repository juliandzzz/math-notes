#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Gelfand--Naimark Duality and the Three Space--Algebra Dualities <p6-note-gelfand>

In @co4-unit-functional and @p5-note-operator-methods, $C^*$-algebras and spectral theory appear as tools inside Hilbert-space operator analysis. Stepping back reveals a much larger architectural pattern that runs across the entire curriculum: *geometry and topology can be recovered contravariantly from rings or algebras of functions*. Commutative $C^*$-algebras are not merely one family of Banach algebras; by the Gelfand--Naimark theorem, unital commutative $C^*$-algebras are contravariantly equivalent to compact Hausdorff spaces, placing functional analysis right beside Stone duality (Part V) and Grothendieck's affine scheme duality (Part X).

== The Three Space--Algebra Dualities <p6-gel-sec-three-dualities>

Throughout this book, three contravariant equivalences translate spaces into algebraic objects by sending a space $X$ to an algebra of functions on $X$, and recovering points of $X$ as characters or prime ideals:

#data-table(
  (
    ([Stone duality (#note-ref(<p5-note-condensed>, [Part V]))],
      [$op("ProFin")$ (profinite / Stone spaces)],
      [$op("BoolAlg")$ (Boolean algebras)],
      [$X |-> op("Clopen")(X) = C(X, {0, 1})$],
      [$B |-> op("Hom")_"Bool" (B, {0, 1})$]),
    ([Gelfand--Naimark (this note)],
      [$op("CompHaus")$ (compact Hausdorff spaces)],
      [$op("CommCStar")_1$ (unital commutative $C^*$-algebras)],
      [$X |-> C(X, CC)$],
      [$A |-> Delta(A) = op("Hom")_"Alg" (A, CC)$]),
    ([Affine schemes (#part-ref(<ag-unit-schemes>, [Part X]))],
      [$op("AffSch")$ (affine schemes)],
      [$op("CRing")$ (commutative unital rings)],
      [$(X, cal(O)_X) |-> cal(O)_X (X)$],
      [$R |-> op("Spec")(R)$ (prime ideals)]),
  ),
  columns: (1.1fr, 1.15fr, 1.15fr, 1.05fr, 1.15fr),
  header: ([Duality], [Geometric category], [Algebraic category], [Space $->$ Algebra], [Algebra $->$ Space]),
  size: 9pt,
  inset: 4.5pt,
)

In the Stone and Gelfand rows, continuous maps correspond to pullback homomorphisms, and closed subspaces correspond to quotient algebras (by closed ideals in the $C^*$ case). In the affine row the maps are scheme morphisms, and closed *subschemes*, not merely closed subsets, correspond to quotient rings. Finite disjoint unions in all three rows correspond to finite direct products of algebras. What separates the rows is the *regularity of the probe functions*: locally constant ${0, 1}$-valued functions detect only totally disconnected topology; continuous $CC$-valued functions detect arbitrary compact Hausdorff topology; and abstract commutative rings allow nilpotents and non-reduced infinitesimal structure.

== Unital $C^*$-Algebras, Characters, and the Gelfand Spectrum <p6-gel-sec-spectrum>

#definition([Unital $C^*$-algebra and spectrum])[
  A *unital $C^*$-algebra* is a unital complex Banach algebra $A$ equipped with a conjugate-linear involution $a |-> a^*$ satisfying $(a b)^* = b^* a^*$ and the *$C^*$-identity*
  $
    norm(a^* a) = norm(a)^2 quad (forall a in A).
  $
  An element $a in A$ is *self-adjoint* if $a^* = a$, *unitary* if $a^* a = a a^* = 1$, and *normal* if $a^* a = a a^*$. Its *spectrum* is $sigma_A (a) := {lambda in CC : lambda dot 1 - a " is not invertible in " A}$.
] <p6-gel-def-cstar>

Remarkably, the $C^*$-identity makes the norm *algebraically unique*: in a nonzero algebra, for any normal element $a in A$, $norm(a) = r(a) := sup {|lambda| : lambda in sigma_A (a)}$ (the spectral radius), and for any $a in A$, $norm(a) = sqrt(r(a^* a))$. In particular, every $*$-isomorphism between $C^*$-algebras is automatically isometric.

#definition("Character space (Gelfand spectrum) and Gelfand transform")[
  Let $A$ be a unital commutative complex Banach algebra (in particular, a commutative unital $C^*$-algebra).
  + A *character* of $A$ is a nonzero unital algebra homomorphism $chi : A -> CC$. The set of all characters is the *character space* (or *Gelfand spectrum*) $Delta(A) subset.eq A^*$, equipped with the weak-$*$ topology (the coarsest topology making $chi |-> chi(a)$ continuous for every $a in A$).
  + The *Gelfand transform* is the evaluation map $Gamma : A -> C(Delta(A), CC)$ defined by
    $
      Gamma(a)(chi) := chi(a) quad (a in A, chi in Delta(A)).
    $
] <p6-gel-def-spectrum>

#proposition("Compactness of the character space and spectrum identification")[
  Let $A$ be a commutative unital Banach algebra.
  + Every character $chi in Delta(A)$ is automatically continuous with $norm(chi) <= 1$ (with equality when $norm(1)=1$), and $Delta(A)$ is a compact Hausdorff topological space (nonempty whenever $A != 0$).
  + For every $a in A$, the image of the Gelfand transform equals the spectrum: $Gamma(a)(Delta(A)) = sigma_A (a)$.
  + When $A$ is a commutative unital $C^*$-algebra, every character preserves the involution ($chi(a^*) = overline(chi(a))$), so $Gamma : A -> C(Delta(A), CC)$ is a unital $*$-homomorphism.
] <p6-gel-prop-spectrum-comphaus>

#proof-sketch[
  If $abs(chi(a)) > norm(a)$, then $norm(a slash chi(a)) < 1$, so $1 - a slash chi(a)$ is invertible by the Neumann series; applying $chi$ yields $chi(1 - a slash chi(a)) = 0$, contradiction. Hence $norm(chi) <= 1$, and $chi(1)=1$ gives equality when $norm(1)=1$. Thus $Delta(A)$ is a weak-$*$-closed subset of the closed unit ball of $A^*$, hence compact Hausdorff by Banach--Alaoglu (@p5-note-lp). By the Gelfand--Mazur theorem, maximal ideals of $A$ correspond bijectively to kernels of characters, so $lambda in sigma_A (a) <==> lambda dot 1 - a$ lies in some maximal ideal $<==> exists chi in Delta(A)$ with $chi(a) = lambda$. For a $C^*$-algebra, decomposing $a = x + i y$ with $x, y$ self-adjoint reduces $chi(a^*) = overline(chi(a))$ to proving $chi(x) in RR$ for $x = x^*$, which follows because $u_t = exp(i t x)$ is unitary ($norm(u_t) = 1$) for all $t in RR$, forcing $|e^(i t chi(x))| = |chi(u_t)| <= 1$ for all $t in RR$.
] <p6-gel-proof-spectrum-comphaus>

== The Commutative Gelfand--Naimark Theorem and Functional Calculus <p6-gel-sec-gn>

#theorem("Commutative Gelfand\u{2013}Naimark theorem")[
  For every commutative unital $C^*$-algebra $A$, the Gelfand transform
  $
    Gamma : A -> C(Delta(A), CC), quad Gamma(a)(chi) = chi(a)
  $
  is an isometric $*$-isomorphism of unital $C^*$-algebras.
] <p6-gel-thm-commutative-gn>

#proof[
  For $A=0$ both algebras are zero, since $Delta(A)=emptyset$. Otherwise, by @p6-gel-prop-spectrum-comphaus, $Gamma$ is a unital $*$-homomorphism with $norm(Gamma(a))_infinity = sup_(chi in Delta(A)) |chi(a)| = sup_(lambda in sigma_A (a)) |lambda| = r(a)$. Because $A$ is commutative, every $a in A$ is normal, so the $C^*$-identity gives $norm(a^2)^2 = norm((a^2)^* a^2) = norm((a^* a)^2) = norm(a^* a)^2 = norm(a)^4$, and by induction $norm(a^(2^k)) = norm(a)^(2^k)$; taking $2^k$-th roots and applying Beurling's spectral radius formula $r(a) = lim_(n -> infinity) norm(a^n)^(1 slash n)$ yields $norm(a) = r(a) = norm(Gamma(a))_infinity$. Thus $Gamma$ is an isometry, so its image $Gamma(A) subset.eq C(Delta(A), CC)$ is closed. Since $Gamma(A)$ is a unital $*$-subalgebra (closed under complex conjugation) that separates points of $Delta(A)$ by definition ($chi_1 != chi_2 ==> exists a, chi_1(a) != chi_2(a)$), the complex Stone--Weierstrass theorem implies $Gamma(A) = C(Delta(A), CC)$.
] <p6-gel-proof-commutative-gn>

#theorem("Gelfand\u{2013}Naimark duality as an equivalence of categories")[
  Let $op("CompHaus")$ be the category of compact Hausdorff spaces and continuous maps, and let $op("CommCStar")_1$ be the category of commutative unital $C^*$-algebras and unital $*$-homomorphisms. We include the empty space and its zero function algebra, using $1=0$ there. The functors
  $
    C(-, CC) : op("CompHaus")^op -> op("CommCStar")_1, quad Delta(-) : op("CommCStar")_1 -> op("CompHaus")^op
  $
  form an equivalence of categories: $Gamma_A : A tilde.equiv C(Delta(A), CC)$ is natural in $A$, and the evaluation map $op("ev")_X : X tilde.equiv Delta(C(X, CC))$, $x |-> (f |-> f(x))$, is a natural homeomorphism for every compact Hausdorff space $X$.
] <p6-gel-thm-duality-equiv>

One immediate payoff is the *continuous functional calculus* for normal elements, which is the starting point for the projection-valued spectral theorem.

#corollary("Continuous functional calculus for normal elements")[
  Let $A$ be any (possibly noncommutative) unital $C^*$-algebra and let $a in A$ be a normal element ($a^* a = a a^*$). Let $C^*(1, a) subset.eq A$ be the closed $*$-subalgebra generated by $1$ and $a$. Then $C^*(1, a)$ is a commutative unital $C^*$-algebra, the evaluation map $Delta(C^*(1, a)) -> sigma_A (a)$, $chi |-> chi(a)$, is a homeomorphism, and inverting the Gelfand transform yields a unique isometric unital $*$-isomorphism
  $
    Phi_a : C(sigma_A (a), CC) tilde.equiv C^*(1, a) subset.eq A
  $
  sending the coordinate function $z |-> z$ to $a$ (and $f |-> f(a)$), with $sigma_A (f(a)) = f(sigma_A (a))$ (spectral mapping theorem).
] <p6-gel-cor-cfc>

== Noncommutative Topology and the GNS Construction <p6-gel-sec-gns>

What happens when $A$ is *not* commutative (such as $B(H)$ on a Hilbert space $H$, or matrix algebras $M_n (CC)$)? A noncommutative $C^*$-algebra can have *no characters at all* ($Delta(M_2 (CC)) = emptyset$), so it cannot be $C(X, CC)$ for any classical space $X$. Yet Gelfand--Naimark duality motivates treating unital $C^*$-algebras as algebras of continuous functions on virtual "noncommutative compact Hausdorff spaces" (the locally compact analogue allows nonunital algebras): points are replaced by *states* (positive linear functionals $phi : A -> CC$ with $phi(1) = 1$, generalizing Radon probability measures on $X$ by the Riesz representation theorem!), and functions are represented concretely as operators on a Hilbert space.

#theorem("Gelfand\u{2013}Naimark\u{2013}Segal (GNS) representation theorem")[
  Let $A$ be a unital $C^*$-algebra and let $phi : A -> CC$ be a *state* (a linear functional satisfying $phi(a^* a) >= 0$ for all $a in A$ and $phi(1) = 1$). Then there exist a Hilbert space $H_phi$, a unital $*$-homomorphism $pi_phi : A -> B(H_phi)$, and a unit cyclic vector $xi_phi in H_phi$ such that
  $
    phi(a) = lr(chevron.l pi_phi (a) xi_phi, xi_phi chevron.r) quad (forall a in A).
  $
  Taking the direct sum over all states yields a faithful isometric $*$-representation $pi : A arrow.r.hook B(H)$: every abstract $C^*$-algebra is isometrically $*$-isomorphic to a norm-closed $*$-subalgebra of bounded operators on a Hilbert space.
] <p6-gel-thm-gns>

#proof-sketch[
  Use the first-slot-linear form $lr(chevron.l a, b chevron.r)_phi = phi(b^* a)$. By Cauchy--Schwarz for positive functionals, its null space $N_phi = {a in A : phi(a^* a) = 0}$ is a linear subspace. For $a,b in A$, $a^* a <= norm(a)^2 dot 1$ gives $phi(b^* a^* a b) <= norm(a)^2 phi(b^* b)$. This makes $N_phi$ a left ideal and bounds left multiplication $pi_phi (a)([b]) = [a b]$ on the quotient. The Hilbert completion gives $H_phi$, with cyclic unit vector $xi_phi = [1]$ and $lr(chevron.l pi_phi (a) xi_phi, xi_phi chevron.r) = phi(a)$. States separate nonzero positive elements (via Hahn--Banach on the self-adjoint part), so the direct sum $plus.o.big_phi pi_phi$ is faithful and therefore isometric. For nonunital $A$, apply the unital result to the unitization and restrict the representation to $A$.
] <p6-gel-proof-gns>

#remark("What Gelfand duality covers\u{2014}and what remains measure-theoretic")[
  Gelfand duality reduces the continuous functional calculus and topological invariants of $C^*$-algebras (for instance, the Serre--Swan correspondence between complex vector bundles over $X$ and finitely generated projective $C(X)$-modules) to pure algebra. Passing from continuous functional calculus $C(sigma(T))$ to the *Borel* functional calculus and projection-valued spectral measures (@p5-note-operators) still requires the Riesz--Markov--Kakutani representation theorem and weak-operator closures (von Neumann algebras, "noncommutative measure theory").
] <p6-gel-rem-ncg>

== Exercises <p6-gel-sec-exercises>

#exercise("Evaluating the Gelfand spectrum of finite-dimensional and continuous algebras")[
  Compute $Delta(CC^n)$ and verify directly that the evaluation map $X -> Delta(C(X, CC))$ is a homeomorphism for every compact Hausdorff space $X$ (using Urysohn's lemma for injectivity and compactness of $X$ to show every maximal ideal of $C(X, CC)$ consists of functions vanishing at a single point).
] <p6-gel-exer-ev-homeo>

#exercise("Pullback of closed subspaces as quotients by ideals")[
  Under Gelfand--Naimark duality (@p6-gel-thm-duality-equiv), show that a closed subset $K subset.eq X$ corresponds to the closed two-sided ideal $I_K = {f in C(X, CC) : f|_K = 0}$ with $C(X, CC) slash I_K tilde.equiv C(K, CC)$ (via Tietze's extension theorem).
] <p6-gel-exer-ideals>

#exercise("Square roots of positive elements via continuous functional calculus")[
  Using @p6-gel-cor-cfc, prove that every self-adjoint element $a$ in a unital $C^*$-algebra with $sigma_A (a) subset.eq [0, infinity)$ has a unique positive square root $b in C^*(1, a)$ satisfying $b^* = b$, $sigma_A (b) subset.eq [0, infinity)$, and $b^2 = a$.
] <p6-gel-exer-sqrt>

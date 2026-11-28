#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Abstract Harmonic Analysis: Pontryagin and Peter--Weyl Duality <p7-note-abstract-harmonic>

Across this book, Fourier analysis has appeared three separate times: character orthogonality on finite abelian groups (#part-ref(<co4-unit-representation>, [Part IV Chapter 6])), Fourier series on the circle $TT = RR slash ZZ$ (@cha-c04), and the Fourier transform on Euclidean space $RR^n$ (@cha-c05). Each time, the same structural miracles recur: exponentials diagonalize translations, convolution turns into pointwise multiplication, and an $L^2$ Plancherel identity preserves energy. Abstract harmonic analysis explains why these are not analogies but *specializations of a single duality theorem*---Pontryagin duality for locally compact abelian (LCA) groups---and extends the framework to compact non-abelian Lie groups via the Peter--Weyl theorem (#note-ref(<p5-note-lie-reps>, [Part IX Extended Note on Lie-group representations])).

== Locally Compact Abelian Groups and the Pontryagin Dual <p7-aha-sec-lca>

#definition("Locally compact abelian group, Haar measure, and Pontryagin dual")[
  Let $G$ be a *locally compact abelian* (LCA) Hausdorff topological group.
  + By Haar's theorem, $G$ carries a nonzero translation-invariant Borel measure $mu_G$, finite on compact sets, outer regular on Borel sets, and inner regular on open sets. This measure is unique up to a positive scalar multiple.
  + A *(unitary) character* of $G$ is a continuous group homomorphism $chi : G -> SS^1 = {z in CC : |z| = 1}$. The set of all characters forms an abelian group under pointwise multiplication, the *Pontryagin dual* $hat(G) := op("Hom")_"cont" (G, SS^1)$, equipped with the compact-open topology (uniform convergence on compact subsets of $G$).
] <p7-aha-def-lca-dual>

#definition("Abstract Fourier transform and convolution on LCA groups")[
  For $f, g in L^1 (G, mu_G)$, their *convolution* is defined for almost every $x$ by
  $
    (f * g)(x) := integral_G f(y) g(x - y) dif mu_G (y),
  $
  making $L^1 (G)$ a commutative Banach algebra, and the *Fourier transform* $hat(f) : hat(G) -> CC$ is defined by
  $
    hat(f)(chi) := integral_G f(x) overline(chi(x)) dif mu_G (x) quad (chi in hat(G)).
  $
  Translation invariance of $mu_G$ immediately yields the convolution law $hat(f * g)(chi) = hat(f)(chi) hat(g)(chi)$ and the translation-modulation law $hat(tau_a f)(chi) = overline(chi(a)) hat(f)(chi)$ where $(tau_a f)(x) = f(x - a)$.
] <p7-aha-def-fourier-lca>

== Pontryagin Duality and Plancherel's Theorem <p7-aha-sec-pontryagin>

#theorem("Pontryagin duality and abstract Plancherel theorem")[
  Let $G$ be a locally compact abelian group with Pontryagin dual $hat(G)$.
  + *(Pontryagin duality)* $hat(G)$ is again an LCA group, and the canonical evaluation map
    $
      Phi_G : G -> hat(hat(G)), quad Phi_G (x)(chi) := chi(x)
    $
    is an isomorphism of topological groups. Moreover, $G$ is compact iff $hat(G)$ is discrete, and $G$ is discrete iff $hat(G)$ is compact.
  + *(Fourier inversion and Plancherel)* Given a Haar measure $mu_G$ on $G$, there exists a unique *dual Haar measure* $mu_(hat(G))$ on $hat(G)$ such that every $f in L^1 (G)$ with $hat(f) in L^1 (hat(G))$ satisfies $f(x) = integral_(hat(G)) hat(f)(chi) chi(x) dif mu_(hat(G))(chi)$ a.e., and the Fourier transform on $L^1 (G) inter L^2 (G)$ extends uniquely to a unitary isomorphism
    $
      cal(F) : L^2 (G, mu_G) tilde.equiv L^2 (hat(G), mu_(hat(G))).
    $
] <p7-aha-thm-pontryagin>

In the general LCA setting, Pontryagin duality is proved via Gelfand--Naimark theory (#note-ref(<p6-note-gelfand>, [Part VI Extended Note on Gelfand duality])): the Gelfand spectrum of the commutative Banach algebra $L^1 (G)$ is canonically homeomorphic to $hat(G)$, and Bochner's characterization of positive-definite functions supplies Fourier inversion. On *finite* abelian groups, however, the entire theorem is completely elementary and self-contained:

#proposition("Finite Pontryagin duality, orthogonality, and Parseval")[
  Let $G$ be a finite abelian group equipped with the counting measure (and $hat(G)$ with the normalized measure $1 slash |G|$ times counting measure). Then:
  + *(Character orthogonality)* For every $chi in hat(G)$, $sum_(x in G) chi(x) = |G|$ if $chi = 1$ and $0$ otherwise; dually, for every $x in G$, $sum_(chi in hat(G)) chi(x) = |G|$ if $x = 0$ and $0$ otherwise.
  + *(Cardinality and duality)* $|hat(G)| = |G|$, and the evaluation map $Phi_G : G -> hat(hat(G))$ is a group isomorphism.
  + *(Inversion and Parseval)* For every $f : G -> CC$, $f(x) = (1 slash |G|) sum_(chi in hat(G)) hat(f)(chi) chi(x)$ and
    $
      sum_(x in G) |f(x)|^2 = 1 / |G| sum_(chi in hat(G)) |hat(f)(chi)|^2.
    $
] <p7-aha-prop-finite-pontryagin>

#proof[
  If $chi != 1$, pick $y in G$ with $chi(y) != 1$; reindexing $x |-> x + y$ gives $chi(y) sum_x chi(x) = sum_x chi(x)$, forcing $sum_x chi(x) = 0$. By the structure theorem for finite abelian groups, $G tilde.equiv product_j ZZ slash d_j ZZ$; since $hat(G_1 times G_2) tilde.equiv hat(G_1) times hat(G_2)$ and $hat(ZZ slash d ZZ) tilde.equiv ZZ slash d ZZ$ via $k |-> (m |-> e^(2 pi i k m slash d))$, we obtain $|hat(G)| = |G|$ and $hat(G)$ separates points of $G$. Hence $Phi_G : G -> hat(hat(G))$ is injective between finite sets of equal cardinality $|G| = |hat(G)| = |hat(hat(G))|$, hence an isomorphism! Applying the first orthogonality relation to $Phi_G (x) in hat(hat(G))$ yields the dual orthogonality $sum_chi chi(x) = |G| delta_(x, 0)$. Expanding $(1 slash |G|) sum_chi hat(f)(chi) chi(x) = (1 slash |G|) sum_y f(y) sum_chi chi(x - y) = f(x)$ gives inversion, and summing $|hat(f)(chi)|^2 = sum_(x, y) f(x) overline(f(y)) chi(y - x)$ over $chi in hat(G)$ yields Parseval.
] <p7-aha-proof-finite-pontryagin>

== Non-Abelian Compact Groups and the Peter--Weyl Theorem <p7-aha-sec-peter-weyl>

When a compact group $K$ is *non-abelian* (such as $op("SU")(2)$ or $op("SO")(3)$ in #part-ref(<co4-unit-lie>, [Part IX Chapter 2])), one-dimensional characters $K -> SS^1$ no longer separate points (for instance, $op("SU")(2)$ has *no* nontrivial 1-dimensional characters at all because it equals its own commutator subgroup!). The replacement for $hat(G)$ is the set $hat(K)$ of isomorphism classes of finite-dimensional *irreducible unitary representations* $(pi, V_pi)$ of $K$, and the replacement for exponentials $chi(x)$ is the family of *matrix coefficients* $x |-> lr(chevron.l v, pi(x) w chevron.r)$.

#theorem("Peter\u{2013}Weyl theorem")[
  Let $K$ be a compact Hausdorff group with normalized Haar probability measure $mu_K$ ($mu_K (K) = 1$), and let $hat(K)$ denote the set of isomorphism classes of irreducible continuous unitary representations of $K$ (each finite-dimensional).
  + *(Density in $C(K)$)* The linear span of all matrix coefficients $x |-> lr(chevron.l v, pi(x) w chevron.r)$ ($pi in hat(K)$, $v, w in V_pi$) is a unital $*$-subalgebra that is uniformly dense in $C(K, CC)$.
  + *(Schur orthogonality and $L^2$ decomposition)* Choosing an orthonormal basis of each $V_pi$, the rescaled matrix entries $sqrt(dim V_pi) pi_(i j)$ form an orthonormal basis of $L^2 (K, mu_K)$, yielding a canonical unitary isomorphism of $(K times K)$-representations:
    $
      L^2 (K, mu_K) tilde.equiv plus.o.big_(pi in hat(K)) V_pi times.o V_pi^* tilde.equiv plus.o.big_(pi in hat(K)) op("End")(V_pi).
    $
] <p7-aha-thm-peter-weyl>

#data-table(
  (
    ([Finite abelian $G = ZZ slash n ZZ$], [$ZZ slash n ZZ$], [Discrete Fourier transform (DFT) & Parseval]),
    ([Circle $TT = RR slash ZZ$ (@cha-c04)], [$ZZ$ (discrete)], [Classical Fourier series $f(x) = sum_k hat(f)(k) e^(2 pi i k x)$]),
    ([Integers $ZZ$], [$TT$ (compact)], [Fourier series of periodic symbols / Toeplitz operators]),
    ([Euclidean $RR^n$ (@cha-c05)], [$RR^n$ (self-dual)], [Fourier integral & Plancherel $L^2(RR^n) tilde.equiv L^2(RR^n)$]),
    ([$p$-adic field $QQ_p$ (#part-ref(<ant6-def-padic>, [Part X]))], [$QQ_p$ (self-dual)], [Tate's thesis & local harmonic analysis]),
    ([Compact non-abelian $K$ (#note-ref(<p5-note-lie-reps>, [Part IX]))], [$hat(K)$ (irreps)], [Peter--Weyl matrix-coefficient expansion (e.g. spherical harmonics on $op("SO")(3)$)]),
  ),
  columns: (1.25fr, 1.05fr, 1.9fr),
  header: ([Group $G$], [Dual $hat(G)$], [Classical theory recovered]),
  size: 9pt,
  inset: 4.5pt,
)

#reference-note[
  See G. B. Folland, *A Course in Abstract Harmonic Analysis* (2nd ed., 2016), Chs. 4--5, and A. Deitmar & S. Echterhoff, *Principles of Harmonic Analysis* (2nd ed., 2014). The Lean 4 companion module `ComplexHarmonicAnalysis.AbstractHarmonicAnalysis` formalizes the finite Pontryagin duality, orthogonality, Fourier inversion, Parseval identity, and convolution algebra laws (#ref(<p7-aha-def-lca-dual>)--@p7-aha-prop-finite-pontryagin) directly in Mathlib.
]

== Exercises <p7-aha-sec-exercises>

#exercise([Self-duality of $RR$ and duality of $TT$ and $ZZ$])[
  Prove directly that every continuous homomorphism $chi : RR -> SS^1$ has the form $chi(x) = e^(2 pi i xi x)$ for a unique $xi in RR$ (giving $hat(RR) tilde.equiv RR$), and that every continuous homomorphism $TT -> SS^1$ has the form $x + ZZ |-> e^(2 pi i k x)$ for a unique $k in ZZ$ (giving $hat(TT) tilde.equiv ZZ$).
] <p7-aha-exer-r-t>

#exercise("Poisson summation as Pontryagin duality for a closed subgroup")[
  For a closed subgroup $H subset.eq G$ of an LCA group, define its *annihilator* $H^perp := {chi in hat(G) : chi|_H = 1}$. Verify that $hat(G slash H) tilde.equiv H^perp$ and $hat(H) tilde.equiv hat(G) slash H^perp$. For $H = ZZ subset.eq RR$, identify $H^perp$ with $ZZ$. For a Schwartz function $f$ on $RR$, periodize it as $sum_(n in ZZ) f(x + n)$, show that its Fourier coefficients are $hat(f)(k)$ for $k in H^perp$, and evaluate the series at $x = 0$ to obtain $sum_(n in ZZ) f(n) = sum_(k in ZZ) hat(f)(k)$.
] <p7-aha-exer-poisson>

#exercise("Peter\u{2013}Weyl on a finite non-abelian group")[
  Specialize @p7-aha-thm-peter-weyl to a finite group $K$ (with counting measure normalized by $1 slash |K|$) and verify that it reproduces Maschke's decomposition of the regular representation and the sum-of-squares formula $|K| = sum_(pi in hat(K)) (dim V_pi)^2$ (#part-ref(<co4-unit-representation>, [Part IV Chapter 6])).
] <p7-aha-exer-finite-pw>

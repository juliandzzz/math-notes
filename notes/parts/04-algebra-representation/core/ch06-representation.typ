#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, reference-note, lean-source
#import "/notes/parts/04-algebra-representation/lib.typ": reading-guide
#import "/notes/common/lean.typ": lean-snippet

= Representation Theory <co4-unit-representation>

In Chapter 1, finite groups such as $S_3$, $ZZ slash n ZZ$, and $Q_8$ encode abstract symmetries through multiplication tables, yet an abstract multiplication table gives no access to vector addition, eigenvalues, or traces. How can we study a group by letting its elements act as invertible linear operators on a vector space $V$---say, permuting the three coordinate axes of $RR^3$ or $CC^3$ for $S_3$, or rotating $RR^2$ by $90 degree$ for $ZZ slash 4 ZZ$---so that every question about the group action becomes a problem in Chapter 5 linear algebra?

Once $G$ acts linearly on $V$, three structural questions arise immediately. First, can every linear action be decomposed cleanly into minimal invariant building blocks, or can an invariant line inside $k^2$ trap a shear matrix like $mat(1, 1; 0, 1)$ with no invariant complement (over $CC$ for $ZZ$, or over $FF_p$ for $ZZ slash p ZZ$)? Second, which linear maps commute with the group action, and what structure do they force on those minimal building blocks? Third, over $CC$, can we compress a finite-group action into a single list of traces---one scalar per conjugacy class---whose inner products automatically read off every building block?

#prerequisites[
  - *Formal Part IV Core:* Groups, subgroups, cosets, conjugacy classes, group homomorphisms, kernels, and group actions from @co3-unit-groups (@co3-thm-lagrange, @co3-thm-first-iso, @co3-def-action); rings, ideals, quotient rings, and finite fields $FF_p$ from @co3-unit-rings (@co3-def-ring, @co3-def-field, @co3-thm-quotient-field); $R$-modules, direct sums, tensor products, dual spaces, and linear maps from @co3-unit-modules (@co3-def-module, @co3-def-tensor-product, @co3-def-dual); matrix representations, change of basis, eigenvalues over algebraically closed fields, invariant subspaces, diagonalizability, and Hermitian inner products from @co3-unit-operators (@co3-thm-change-of-basis, @co3-thm-eigenvalue-exists, @co3-thm-minimal-polynomial-criterion, @co3-def-inner-product); and functor categories and natural transformations from Part II (#part-ref(<co2-unit-functors>, [Part II, Chapter 2])).
  - *Informal intuition (for motivation only):* Coordinate permutations of axes, $2 times 2$ planar rotations and shears, and complex roots of unity motivate examples without entering Core proofs.
]

#reading-guide((
  ([Linearization, the group algebra, $k[G]$-modules (@co4-u5-sec-representations)], [Etingof #("\u{00A7}")#("\u{00A7}")2.1--2.3], [---], [---]),
  ([Subrepresentations, irreducible and indecomposable (@co4-u5-sec-representations)], [Etingof #("\u{00A7}")2.3], [---], [---]),
  ([Direct sums, tensor products, duals (@co4-u5-def-constructions)], [Etingof #("\u{00A7}")2.3, #("\u{00A7}")4.4], [---], [---]),
  ([Schur's lemma (@co4-u5-sec-schur)], [Etingof #("\u{00A7}")2.3 (Prop. 2.3.9, Cor. 2.3.10)], [---], [---]),
  ([Semisimplicity, density, Maschke's theorem (@co4-u5-sec-maschke)], [Etingof #("\u{00A7}")#("\u{00A7}")3.1--3.2, #("\u{00A7}")4.1], [---], [---]),
  ([Characters and their orthogonality (@co4-u5-sec-characters)], [Etingof #("\u{00A7}")4.2, #("\u{00A7}")4.5], [---], [---]),
  ([Character tables: $S_3$, $Q_8$, cyclic groups (@co4-u5-sec-s3, @co4-u5-sec-small-groups)], [Etingof #("\u{00A7}")4.8], [---], [---]),
  ([Outlook: $op("sl")(2)$ and Lie groups (@co4-u5-sec-connections)], [Etingof #("\u{00A7}")2.15; #note-ref(<p5-note-lie-reps>, [Part IX Extended Note])], [---], [---]),
))

Throughout $k$ is a field and $op("GL")_k (V)$ is the group of invertible $k$-linear maps of $V$. When $V$ is a topological vector space and $G$ a topological group, one usually requires $(g, v) |-> rho(g) v$ to be continuous, and smooth for a Lie group. These are *extra* hypotheses: an abstract homomorphism need not be continuous, and most of this chapter is purely algebraic. Part IX's Chapter 8 gives the finite-dimensional smooth Lie-group definition (#part-ref(<co4-u6-def-lie-group>, [Definition of a Lie group])), and #part-ref(<co4-unit-connections>, [Part IX Chapter 9, "Connecting the Structures: Comparison and Formalization"]) treats the Lie case. The character tables below are computed directly from the definitions rather than quoted from Etingof #("\u{00A7}")4.8.

== Representations and Intertwiners <co4-u5-sec-representations>

#recall("Modules, tensor products, duals, and functors (Chapter 3 and Part II)")[
  By @co3-def-module, a left $R$-module is an abelian group equipped with an associative, unital scalar action by a ring $R$. By @co3-def-tensor-product and @co3-def-dual, $V times.o W$ converts bilinear maps out of $V times W$ into linear maps, and $V^* = op("Hom")_k (V, k)$ is the dual space. By #part-ref(<co2-unit-functors>, [Part II, Chapter 2]), a functor $F : cal(C) -> cal(D)$ sends objects to objects and morphisms to morphisms preserving identities and composition, and a natural transformation between functors matches morphism squares.
]

Linearizing a group $G$ means mapping its elements to invertible linear operators on a vector space $V$ in a way that respects the group multiplication.

#definition("Representation")[
  Let $G$ be a group and $k$ a field. A _representation_ of $G$ over $k$ on a $k$-vector space $V$ is a group homomorphism $rho : G -> op("GL")_k (V)$, equivalently a linear left action $G times V -> V$, $(g, v) |-> rho(g) v$: for all $g, h in G$, $v, w in V$, and $c in k$,
  $
    rho(e) &= id_V, & quad rho(g h) &= rho(g) compose rho(h), \
    rho(g)(v + w) &= rho(g) v + rho(g) w, & quad rho(g)(c v) &= c rho(g) v.
  $
  Its _dimension_ (or _degree_) is $dim_k V$; it is _finite-dimensional_ when $dim_k V < infinity$.
] <co4-u5-def-representation>

#example([Trivial, sign, permutation, and rotation representations])[
  (a) Every group $G$ has the *trivial representation* on $V = k$, sending every $g in G$ to $1_k$.

  (b) The symmetric group $S_3$ has the *sign representation* $rho_- : S_3 -> op("GL")_1(k) = k^times$ sending $sigma |-> op("sgn")(sigma) = plus.minus 1$, and the *permutation representation* on $k^3$ defined on basis vectors by $rho_"perm" (sigma)(e_i) = e_(sigma(i))$ (for instance, $rho_"perm" ((1 2))(x_1, x_2, x_3) = (x_2, x_1, x_3)$).

  (c) The cyclic group $ZZ slash 4 ZZ = lr(chevron.l sigma chevron.r)$ acts on $RR^2$ by $rho(sigma^m) = mat(0, -1; 1, 0)^m$, rotating the plane through $90 degree$ at each step.
] <co4-u5-ex-basic-reps>

Just as linear maps connect vector spaces and homomorphisms connect groups, the right maps between two representations of $G$ are linear maps that commute with the action of every group element.

#definition("Intertwiner and isomorphism")[
  Let $(V, rho_V)$ and $(W, rho_W)$ be representations of $G$. A $k$-linear map $phi : V -> W$ is an _intertwiner_ (a $G$-equivariant map, or a morphism of representations) if
  $ forall g in G, quad phi compose rho_V (g) = rho_W (g) compose phi. $
  The intertwiners form a $k$-vector space $op("Hom")_G (V, W)$; an invertible intertwiner is an _isomorphism_, and $V tilde.equiv W$ means that one exists.
] <co4-u5-def-intertwiner>

With these morphisms, representations of $G$ over $k$ form a category $op("Rep")_k (G)$; composition is that of linear maps, so $op("Hom")_G (V, W)$ is a $k$-vector space and composition is $k$-bilinear.

#example([An intertwiner versus a non-equivariant linear map])[
  Let $S_3$ act on $V = k^3$ by permuting coordinates (@co4-u5-ex-basic-reps) and trivially on $W = k$. The sum map $phi : k^3 -> k$, $phi(x_1, x_2, x_3) = x_1 + x_2 + x_3$, is an intertwiner because permuting the entries does not change their sum: $phi(rho_V (sigma) x) = phi(x) = rho_W (sigma) phi(x)$ for all $sigma in S_3$. By contrast, the first-coordinate projection $psi(x_1, x_2, x_3) = x_1$ is linear but *not* an intertwiner, because $psi(rho_V ((1 2)) e_1) = psi(e_2) = 0 != 1 = psi(e_1)$.
] <co4-u5-ex-intertwiner>

Passing from $G$ to formal $k$-linear combinations of group elements packages the group law and scalar linearity into a single associative ring.

#definition("Group algebra")[
  Let $G$ be a group and $k$ a field. The *group algebra* $k[G]$ is the $k$-vector space with basis $(e_g)_(g in G)$ (often written simply $g$), equipped with the unique $k$-bilinear multiplication extending $e_g e_h = e_(g h)$ and unit $1 = e_e$. For finite $G$, $dim_k k[G] = |G|$.
] <co4-u5-def-group-algebra>

Because elements of $k[G]$ are finite linear combinations $sum_(g in G) a_g g$ (with multiplication associative by associativity in $G$), a representation can be read simultaneously in group-homomorphism, module-theoretic, and functorial terms.

#proposition("Three descriptions of a representation")[
  Let $G$ be a group, $k$ a field and $V$ a $k$-vector space. The following are equivalent:
  + a group homomorphism $rho : G -> op("GL")_k (V)$;
  + a left $k[G]$-module structure on $V$;
  + a functor $F : bold(B) G -> op("Vect")_k$ with $F(*) = V$, where $bold(B) G$ is the one-object category of $G$.

  Under the third description, a natural transformation $F => F'$ is exactly an intertwiner $F(*) -> F'(*)$.
] <co4-u5-prop-descriptions>

#proof[
  *Proof strategy.* Extend a group action $k$-linearly to the basis $(g)_(g in G)$ of $k[G]$ to pass between (a) and (b), and identify the single object $*$ and endomorphisms $G$ of $bold(B) G$ with $V$ and $rho(g)$ to pass between (a) and (c).

  *(a) $<=>$ (b).* Given $rho$, set

  $
    (sum_(g in G) a_g g) dot v = sum_(g in G) a_g rho(g) v
  $
  (where only finitely many $a_g$ are nonzero). Then $(g h) dot v = rho(g h) v = rho(g)(rho(h) v) = g dot (h dot v)$, $e dot v = rho(e) v = v$, and distributivity over $k$ and $V$ holds by $k$-linearity of each $rho(g)$, making $V$ a left $k[G]$-module. Conversely, given a $k[G]$-module $V$, restricting to $k = k dot e$ recovers the $k$-vector space structure and setting $rho(g) v = g dot v$ satisfies $rho(g h) = rho(g) rho(h)$ and $rho(g) rho(g^(-1)) = 1_V$, so $rho$ lands in $op("GL")_k (V)$.

  *(a) $<=>$ (c).* In $bold(B) G$ there is one object $*$, the morphisms $* -> *$ are the elements of $G$, composition is $g compose h = g h$, and the identity is $e$. A functor $F : bold(B) G -> op("Vect")_k$ gives $V = F(*)$ and $k$-linear maps $F(g) : V -> V$. Its functor laws are $F(e) = 1_V$ and $F(g compose h) = F(g) compose F(h)$, that is $F(g h) = F(g) F(h)$; applying this to $g, g^(-1)$ shows each $F(g)$ is invertible, so $g |-> F(g)$ is a homomorphism $G -> op("GL")_k (V)$. Conversely, a representation defines $F$, and the group-homomorphism laws are the functor laws.

  *(Morphisms.)* A natural transformation $eta : F => F'$ has one component $phi = eta_* : V -> W$, and naturality $phi compose F(g) = F'(g) compose phi$ for every $g in G$ is precisely the intertwiner equation.
]

To classify representations we look for subspaces preserved by the entire group and distinguish representations that cannot be broken down further---either at all or as direct sums.

#definition("Subrepresentation, irreducible, indecomposable")[
  Let $(V, rho_V)$ be a representation of $G$. A subspace $W subset.eq V$ is a _subrepresentation_ if
  $ forall g in G, quad rho_V (g)(W) subset.eq W. $
  A nonzero representation $V$ is _irreducible_ (or _simple_) if $0$ and $V$ are its only subrepresentations, and _indecomposable_ if it is not isomorphic to a direct sum $U plus.o W$ of two nonzero representations:
  $
    V "is irreducible" &<=> forall "subrepresentation" W subset.eq V, thin (W = 0 or W = V), \
    V "is indecomposable" &<=> not exists U, W, thin (U != 0 and W != 0 and V tilde.equiv U plus.o W).
  $
] <co4-u5-def-irreducible>

Every irreducible representation is indecomposable, because a nonzero direct summand is a nonzero proper subrepresentation. The converse is false: the examples below and in @co4-u5-ex-maschke-charp and @co4-u5-ex-unipotent are reducible but indecomposable.

#example([Subrepresentations and characteristic sensitivity in $S_3$ on $k^3$])[
  Let $S_3$ act on $k^3$ by permuting coordinates (@co4-u5-ex-basic-reps). The diagonal line $L = k(1, 1, 1)$ is a $1$-dimensional subrepresentation (every permutation fixes $(1, 1, 1)$), and the hyperplane $W = {(x_1, x_2, x_3) in k^3 : x_1 + x_2 + x_3 = 0}$ is a $2$-dimensional subrepresentation (the kernel of the intertwiner in @co4-u5-ex-intertwiner).

  - If $op("char") k != 3$, then $(1, 1, 1) in.not W$ (since $1 + 1 + 1 = 3 != 0$), so $k^3 = L plus.o W$ decomposes into a direct sum of a $1$-dimensional and a $2$-dimensional subrepresentation.
  - If $op("char") k = 3$, then $1 + 1 + 1 = 0$ in $k$, so $L subset.eq W$. On any invariant line the transpositions act by the same scalar (they are conjugate), which is $1$ or $-1$ since they have order $2$. The common fixed vectors are exactly $L$, whereas the $-1$ eigenspaces of $(1 2)$ and $(1 3)$ are distinct lines and have zero intersection. Thus $L$ is the only invariant line, and it cannot complement $W$. Nor can $L$ have an invariant complement: projecting onto $L$ along such a complement would give an invariant linear functional $k^3 -> k$ nonzero on $L$. Every invariant functional is a scalar multiple of the coordinate sum, which vanishes on $L$. Any nontrivial direct-sum decomposition would have a line as one summand, so $k^3$ is reducible but indecomposable.
] <co4-u5-ex-s3-char3>

Viewing representations as functors or modules imports the standard constructions of linear algebra---direct sums, tensor products, duals, and $op("Hom")$ spaces---into $op("Rep")_k (G)$.

#definition("Direct sum, tensor product and dual")[
  Let $V$ and $W$ be representations of $G$ over $k$. The _direct sum_ $V plus.o W$ carries $rho_(V plus.o W)(g) = rho_V (g) plus.o rho_W (g)$; the _tensor product_ $V times.o W$ carries $rho_(V times.o W)(g) = rho_V (g) times.o rho_W (g)$; the _dual_ $V^* = op("Hom")_k (V, k)$ carries $rho_(V^*)(g) = (rho_V (g)^(-1))^*$; and $op("Hom")_k (V, W)$ carries $(g dot phi)(v) = rho_W (g) phi (rho_V (g^(-1)) v)$, whose $G$-invariant subspace $op("Hom")_k (V, W)^G$ is $op("Hom")_G (V, W)$.
] <co4-u5-def-constructions>

These constructions are functorial and inherit coherence from $op("Vect")_k$, so $op("Rep")_k (G)$ is symmetric monoidal and $k$-linear. Here $V^*$ is the algebraic dual; for a normed or Hilbert space in Part VI, continuous functionals replace algebraic ones, and the two coincide only in finite dimensions. Notice also why the inverse $g^(-1)$ appears in $rho_(V^*)$ and $g dot phi$: taking the dual map reverses composition ($(A B)^* = B^* A^*$), so inverting $g$ restores a *left* action $(g h) dot f = g dot (h dot f)$.

#example([Invariants of $op("Hom")_k$ and splitting $ZZ slash 2 ZZ$ on $k^2$])[
  (a) For any $phi in op("Hom")_k (V, W)$, $g dot phi = phi$ for all $g in G$ means $rho_W (g) compose phi compose rho_V (g)^(-1) = phi$, i.e., $rho_W (g) compose phi = phi compose rho_V (g)$, matching @co4-u5-def-intertwiner.

  (b) Let $G = ZZ slash 2 ZZ = {e, sigma}$ act on $V = k^2$ by swapping coordinates, $rho(sigma)(x, y) = (y, x)$. When $op("char") k != 2$, $V$ splits as $k(1, 1) plus.o k(1, -1)$ (trivial plus sign representation), whereas when $op("char") k = 2$, $(1, 1) = (1, -1)$ is the unique $G$-invariant line and $V$ is indecomposable.
] <co4-u5-ex-constructions>

The group algebra $k[G]$ is not only a ring acting on modules; viewed as a module over itself by left multiplication, it supplies a single canonical representation of $G$.

#definition("Regular representation")[
  Let $k[G]$ have basis $(e_g)_(g in G)$. The _left regular representation_ is $rho_"reg" (g) e_h = e_(g h)$, extended $k$-linearly. For finite $G$, $dim_k k[G] = |G|$ and $rho_"reg" (g)$ is the permutation matrix of left multiplication by $g$.
] <co4-u5-def-regular>

#example([The regular representation of $ZZ slash 2 ZZ$])[
  For $G = ZZ slash 2 ZZ = {e, sigma}$, the basis $(e_e, e_sigma)$ gives $rho_"reg" (e) = I_2$ and $rho_"reg" (sigma) = mat(0, 1; 1, 0)$. The vector $e_e + e_sigma$ is fixed by $G$, spanning a trivial subrepresentation; when $op("char") k != 2$, $e_e - e_sigma$ spans a complementary sign subrepresentation, so $k[G] tilde.equiv V_+ plus.o V_-$.
] <co4-u5-ex-regular-z2>

For any finite $G$ in coprime characteristic, every irreducible representation is a quotient of the regular representation (any nonzero vector generates it) and hence a summand by Maschke's theorem. Over $CC$, each irreducible occurs with multiplicity equal to its dimension (@co4-u5-cor-decomposition).

== Schur's Lemma <co4-u5-sec-schur>

#recall("Eigenvalues over an algebraically closed field (Chapter 5)")[
  By @co3-thm-eigenvalue-exists, every linear operator $phi : V -> V$ on a nonzero finite-dimensional vector space over an algebraically closed field $k$ has at least one eigenvalue $lambda in k$.
]

Irreducibility alone forces every nonzero intertwiner to be invertible because its kernel and image are subrepresentations; restricting $op("End")_G (V)$ from a division ring to scalars $k$ requires an eigenvalue and therefore depends on finite dimension and an algebraically closed field.

#proposition("Schur's lemma")[
  Let $V$ and $W$ be finite-dimensional irreducible representations of a group $G$ over a field $k$, and let $phi : V -> W$ be an intertwiner. Then $phi$ is either zero or an isomorphism. Consequently $op("Hom")_G (V, W) = 0$ whenever $V tilde.equiv.not W$, and $op("End")_G (V) := op("Hom")_G (V, V)$ is a division ring containing $k$ in its center.
] <co4-u5-prop-schur>

#proof[
  *Proof strategy.* Show that $"ker" phi subset.eq V$ and $"im" phi subset.eq W$ are subrepresentations; irreducibility leaves only $(0, W)$ or $(V, 0)$ as possibilities when $phi != 0$.

  Suppose $phi != 0$. For any $v in op("ker") phi$ and $g in G$, $phi(rho_V (g) v) = rho_W (g) phi(v) = 0$, so $op("ker") phi$ is a subrepresentation of $V$. As $V$ is irreducible, $op("ker") phi$ is $0$ or $V$; since $phi != 0$, $op("ker") phi != V$, so $op("ker") phi = 0$ and $phi$ is injective. Similarly, for $w = phi(v) in op("im") phi$, $rho_W (g) w = phi(rho_V (g) v) in op("im") phi$, so $op("im") phi$ is a subrepresentation of $W$. As $W$ is irreducible and $phi != 0$, $op("im") phi = W$, so $phi$ is surjective. Hence $phi$ is a bijective intertwiner; its inverse $phi^(-1)$ also commutes with $G$ (composing $phi compose rho_V (g) = rho_W (g) compose phi$ on left and right with $phi^(-1)$), so $phi$ is an isomorphism.

  Thus $op("Hom")_G (V, W) = 0$ when $V tilde.equiv.not W$. When $V = W$, $op("End")_G (V)$ is a subring of $op("End")_k (V)$ in which every nonzero element has an inverse in $op("End")_G (V)$ (note $V != 0$ by @co4-u5-def-irreducible, so $1_V != 0$), making $op("End")_G (V)$ a division ring; scalar maps $lambda 1_V$ ($lambda in k$) inject into $op("End")_G (V)$ and commute with all $k$-linear maps, so $k$ lies in its center.
]

Over an algebraically closed field such as $CC$, every nonzero intertwiner $phi : V -> V$ has an eigenvalue, collapsing the entire division ring $op("End")_G (V)$ down to scalars.

#corollary("Schur over an algebraically closed field")[
  Let $k$ be algebraically closed and $V$ a finite-dimensional irreducible representation of $G$ over $k$. Then every intertwiner $phi : V -> V$ is a scalar, and $op("End")_G (V) = k dot 1_V tilde.equiv k$.
] <co4-u5-cor-schur-scalar>

#proof[
  Because $V != 0$ is finite-dimensional over the algebraically closed field $k$, @co3-thm-eigenvalue-exists gives an eigenvalue $lambda in k$ of $phi$. The map $phi - lambda 1_V$ is an intertwiner (being a $k$-linear combination of intertwiners) and is not injective because $"ker"(phi - lambda 1_V) != 0$. By @co4-u5-prop-schur, $phi - lambda 1_V = 0$, so $phi = lambda 1_V$. Conversely every scalar $lambda 1_V$ is an intertwiner, and $lambda |-> lambda 1_V$ is a ring isomorphism $k tilde.equiv op("End")_G (V)$.
]

#example([Irreducible complex representations of an abelian group are one-dimensional])[
  Suppose $G$ is abelian and $V$ is a finite-dimensional irreducible representation of $G$ over $CC$ (or any algebraically closed field). Fix any $h in G$; because $G$ is abelian, $rho_V (h) rho_V (g) = rho_V (h g) = rho_V (g h) = rho_V (g) rho_V (h)$ for all $g in G$, so $rho_V (h) : V -> V$ is itself an intertwiner! By @co4-u5-cor-schur-scalar, $rho_V (h) = chi(h) 1_V$ is scalar for every $h in G$. Consequently *every* subspace of $V$ is $G$-invariant; irreducibility forces $dim_CC V = 1$.
] <co4-u5-ex-abelian-irreps>

The Lean region below formalizes the algebraically closed, finite-dimensional form: an intertwining map between irreducible finite-dimensional representations is bijective or zero, and the endomorphism space of an irreducible representation is one-dimensional. The division-ring form over an arbitrary field is not formalized there.

#block(breakable: false)[
  #lean-source("/lean/AlgebraAndRepresentation/RepresentationTheory.lean", "co4-schur")
  #lean-snippet("/lean/AlgebraAndRepresentation/RepresentationTheory.lean", "co4-schur")
]

#remark("The field and the dimension are both used")[
  *The field.* Over $RR$ the scalar conclusion is false. Let $G = ZZ slash 4 ZZ$ act on $V = RR^2$ by rotation through $pi slash 2$, with matrix $J = mat(0, -1; 1, 0)$. A one-dimensional invariant subspace would be a real eigenline of $J$, and $J$ has no real eigenvalue (@co3-ex-eigen-reflection-rotation), so $V$ is irreducible over $RR$. Yet $J$ commutes with the action and is not a real scalar: $op("End")_(RR[G])(V) = {a 1_V + b J : a, b in RR} tilde.equiv CC$ is a proper division ring over $RR$. Complexifying, $CC times.o_RR V tilde.equiv chi_1 plus.o chi_3$ splits, showing that irreducibility is not preserved by extension of scalars.

  *The dimension.* The eigenvalue argument needs an eigenvalue, hence finite dimension. Over $CC$, Dixmier's infinite-dimensional Schur lemma gives the scalar conclusion for irreducible representations with a countable basis (Etingof #("\u{00A7}")2.3, Problem 2.3.18), but the general algebraic statement is not available. In analysis one fixes a topology and restricts to *bounded* intertwiners; the spectral theorem then gives the conclusion for irreducible unitary representations, with boundedness part of the theorem rather than a convenience. An operator defined only on a proper subspace is not an algebraic intertwiner on all of $V$; an everywhere-defined discontinuous intertwiner can be algebraically valid but is excluded in the bounded setting. #part-ref(<co4-unit-connections>, [Part IX Chapter 9, "Connecting the Structures: Comparison and Formalization"]) and #note-ref(<p5-note-lie-reps>, [Part IX's Extended Note on Lie-group representations]) develop these cases.
]

== Maschke's Theorem <co4-u5-sec-maschke>

In @co4-u5-ex-s3-char3 we saw a subrepresentation $L subset.eq k^3$ lose its invariant complement precisely in characteristic $3$, even though $2$ also divides $|S_3| = 6$. We first record the formal notion of complete reducibility.

#definition("Completely reducible (semisimple) representation")[
  A finite-dimensional representation $V$ of $G$ over $k$ is *completely reducible* (or *semisimple*) if it is isomorphic to a finite direct sum of irreducible representations:
  $
    exists V_1, dots, V_r " irreducible", quad V tilde.equiv V_1 plus.o dots.c plus.o V_r.
  $
  The group algebra $k[G]$ is called a *semisimple ring* (for finite $G$) when every finite-dimensional $k[G]$-module---equivalently, as proved below, $k[G]$ itself---is completely reducible.
] <co4-u5-def-semisimple>

Why can a subrepresentation $W subset.eq V$ always be complemented linearly (by extending a basis of $W$ to $V$) yet fail to have a *$G$-invariant* complement? A linear projection $P : V -> V$ onto $W$ need not commute with $G$. When $G$ is finite and $|G| != 0$ in $k$, averaging the conjugates $rho_V (g) P rho_V (g)^(-1)$ over all $g in G$ repairs equivariance while keeping the image inside $W$.

#theorem("Maschke")[
  Let $G$ be a finite group and $k$ a field with $op("char") k divides.not |G|$; equivalently, $|G| dot 1_k != 0$ in $k$. Then every finite-dimensional representation of $G$ over $k$ is a direct sum of irreducibles, and $k[G]$ is a semisimple ring.
] <co4-u5-thm-maschke>

#proof[
  *Proof strategy.* For any subrepresentation $W subset.eq V$, start with an arbitrary linear projection $P : V -> W$ along a vector-space complement $U$, average its conjugates over $G$ to produce a $G$-equivariant projection $overline(P)$ onto $W$, and take $"ker" overline(P)$ as an invariant complement. Induction on $dim_k V$ then decomposes $V$ (and in particular the regular representation $k[G]$, which has dimension $|G|$) into irreducibles.

  Let $V$ be finite-dimensional and $W subset.eq V$ a subrepresentation. Extend a basis of $W$ to $V$ (@co3-thm-field-splits) to obtain a linear complement $U$ with $V = W plus.o U$, and let $P : V -> V$ be the linear projection onto $W$ with kernel $U$, so $P|_W = 1_W$ and $op("im") P = W$. Define

  $
    overline(P) = 1 / abs(G) sum_(g in G) rho_V (g) compose P compose rho_V (g)^(-1);
  $
  the scalar $1 / abs(G)$ exists in $k$ precisely because $|G| dot 1_k != 0$ in $k$. We check three properties of $overline(P)$:

  + *$overline(P)|_W = 1_W$:* for $w in W$, $rho_V (g)^(-1) w$ lies in $W$ (since $W$ is $G$-invariant), so $P(rho_V (g)^(-1) w) = rho_V (g)^(-1) w$, and each summand gives $rho_V (g)(rho_V (g)^(-1) w) = w$; averaging $|G|$ copies of $w$ returns $w$.
  + *$op("im") overline(P) subset.eq W$:* each term $P(rho_V (g)^(-1) v)$ lies in $W$, and $rho_V (g)(W) subset.eq W$, so the sum stays in $W$. Hence $overline(P)^2 = overline(P)$ and $V = W plus.o "ker" overline(P)$ as vector spaces.
  + *$overline(P)$ is an intertwiner:* for any $h in G$,
    $
      rho_V (h) overline(P) rho_V (h)^(-1) &= 1 / abs(G) sum_(g in G) rho_V (h g) P rho_V (h g)^(-1) = overline(P),
    $
    by reindexing $g' = h g$ as $g$ runs over $G$. Therefore $W' = "ker" overline(P)$ is $G$-invariant, and $V = W plus.o W'$ as representations.

  Now induct on $dim_k V$: if $dim_k V = 0$ the empty direct sum works; if $V != 0$ is irreducible, it is already a one-term sum; otherwise pick a proper nonzero subrepresentation $W subset.eq V$, split $V = W plus.o W'$ with $0 < dim_k W, dim_k W' < dim_k V$, and apply induction to $W$ and $W'$. In particular, since $G$ is finite, $dim_k k[G] = |G| < infinity$, so $k[G]$ itself is a direct sum of irreducibles and $k[G]$ is a semisimple ring.
]

Isolating the splitting step from the proof of @co4-u5-thm-maschke gives the invariant-complement formulation directly.

#corollary("Complete reducibility")[
  Under the hypotheses of @co4-u5-thm-maschke, every subrepresentation of a finite-dimensional representation has a $G$-invariant complement, every finite-dimensional representation is a direct sum of irreducibles, and $k[G]$ is a direct sum of irreducibles.
] <co4-u5-cor-complete-reducibility>

#proof[
  The complement is $W' = "ker" overline(P)$ built in the proof of @co4-u5-thm-maschke; repeated splitting terminates because dimensions drop strictly, and applying the theorem to $k[G]$ (of finite dimension $|G|$) decomposes the regular representation.
]

Dropping either finiteness of $G$ or the coprime-characteristic condition $op("char") k divides.not |G|$ breaks Maschke's theorem, as the next two minimal counterexamples show.

#example([Failure of Maschke in characteristic $p$])[
  Let $p$ be prime, $k = FF_p$ and $G = ZZ slash p ZZ = lr(chevron.l  sigma  chevron.r)$. Let $V = k^2$ with $rho(sigma) = mat(1, 1; 0, 1)$. Since $mat(1, 1; 0, 1)^p = mat(1, p; 0, 1) = mat(1, 0; 0, 1)$ in characteristic $p$, this is a well-defined representation. The line $L = k e_1$ is invariant, and there is no invariant complement: any complementary line $k v$ has $v = a e_1 + b e_2$ with $b != 0$, and $rho(sigma) v = (a + b) e_1 + b e_2$ lies in $k v$ only if $(a + b) slash b = a slash b$, forcing $b = 0$, a contradiction. So $V$ is reducible and indecomposable, and $|G| = p = 0$ in $k$, violating the exact hypothesis Maschke requires.

  The group algebra shows the same failure: $k[G] tilde.equiv k[t] slash (t^p - 1)$ and in characteristic $p$ we have $t^p - 1 = (t - 1)^p$, so $k[G] tilde.equiv k[t] slash ((t - 1)^p)$. The element $N = sigma - 1$ is nilpotent ($N^p = 0$), and $(N)$ is the unique maximal ideal of $k[t] slash ((t - 1)^p)$ (every element outside $(N)$ has nonzero constant term $c in k^times$ modulo $t - 1$ and is invertible via the finite geometric sum $(1 + u)^(-1) = sum_(j=0)^(p-1) (-u)^j$ for nilpotent $u$). Consequently $k[G]$ has only one simple module (the trivial representation), is not semisimple, and as a regular representation of dimension $p$ is indecomposable.
] <co4-u5-ex-maschke-charp>

#example([An indecomposable representation of $ZZ$])[
  Let $G = ZZ$ and $V = CC^2$ with $rho(n) = mat(1, n; 0, 1)$. This is a homomorphism because $mat(1, m; 0, 1) mat(1, n; 0, 1) = mat(1, m + n; 0, 1)$. The line $CC e_1$ is invariant, and a complement $CC v$ with $v = a e_1 + b e_2$, $b != 0$, is not invariant because $rho(1) v = (a + b) e_1 + b e_2$ lies in $CC v$ only if $b = 0$. So $V$ is indecomposable and reducible. Here $op("char") CC = 0$, so no characteristic hypothesis fails; what fails is finiteness of $G$, and there is no finite average over $ZZ$.
] <co4-u5-ex-unipotent>

#remark("What replaces averaging for infinite groups")[
  Maschke's proof uses the finite sum $(1 slash |G|) sum_g$ and nothing else. For a compact group, every continuous finite-dimensional representation over $RR$ or $CC$ is completely reducible: average an inner product using Haar measure to make the action orthogonal or unitary, then take invariant orthogonal complements. For the non-compact discrete group $ZZ$, the indecomposable representation of @co4-u5-ex-unipotent is a counterexample. Complete reducibility is a finiteness or compactness phenomenon, never a property of all infinite groups.
]

== Characters and Orthogonality <co4-u5-sec-characters>

Maschke's theorem promises that over $CC$ every finite-dimensional representation $V$ of a finite group $G$ splits as a direct sum of irreducibles---but how can we tell *which* irreducibles appear and with what multiplicities? Recording full matrices $rho_V (g)$ depends on a choice of basis, whereas the sum of diagonal entries is basis-invariant and reduces the entire problem to inner products of functions on conjugacy classes.

#recall("Change of basis and Hermitian inner products (Chapter 5)")[
  By @co3-thm-change-of-basis, changing ordered basis replaces the matrix $A = [T]_B$ of a linear operator by $P^(-1) A P$. By @co3-def-inner-product, a positive-definite Hermitian inner product on a complex vector space satisfies $lr(chevron.l f_1, f_2 chevron.r) = overline(lr(chevron.l f_2, f_1 chevron.r))$ and $lr(chevron.l f, f chevron.r) > 0$ for $f != 0$.
]

We first formalize the trace of a linear endomorphism on a finite-dimensional space and verify its basis independence.

#definition("Trace of a linear endomorphism")[
  Let $V$ be a finite-dimensional $k$-vector space and $T : V -> V$ linear. If $[T]_B = (a_(i j))$ is the matrix of $T$ in an ordered basis $B$, its *trace* is $op("tr")(T) := sum_(i=1)^n a_(i i)$. For any two $n times n$ matrices $A, B$, $op("tr")(A B) = sum_(i, j) A_(i j) B_(j i) = sum_(j, i) B_(j i) A_(i j) = op("tr")(B A)$, so $op("tr")(P^(-1) A P) = op("tr")(A P P^(-1)) = op("tr")(A)$; thus $op("tr")(T)$ is independent of the choice of basis $B$.
] <co4-u5-def-trace>

Taking the trace of each operator $rho_V (g)$ collapses a representation $rho_V : G -> op("GL")_k (V)$ into a single $k$-valued function that is constant on conjugacy classes.

#definition("Character")[
  Let $V$ be a finite-dimensional representation of $G$ over $k$. Its _character_ is $chi_V : G -> k$, $chi_V (g) = op("tr")(rho_V (g))$. A function $f : G -> k$ is a _class function_ if it is constant on conjugacy classes:
  $
    forall g, h in G, quad f(h g h^(-1)) = f(g).
  $
] <co4-u5-def-character>

Since $rho_V (e) = 1_V$, $chi_V (e) = dim_k V$. Every character is a class function because $rho_V (h g h^(-1)) = rho_V (h) rho_V (g) rho_V (h)^(-1)$ and $op("tr")(P A P^(-1)) = op("tr")(A)$ by @co4-u5-def-trace.

#example([Characters of permutation and rotation actions])[
  (a) In the permutation representation of $S_3$ on $k^3$ (@co4-u5-ex-basic-reps), each permutation matrix has a $1$ on the $(i, i)$ diagonal entry precisely when $sigma(i) = i$ and $0$ otherwise, so $chi_(k^3)(sigma)$ equals the number of fixed points of $sigma$: $chi_(k^3)(e) = 3$, $chi_(k^3)((1 2)) = 1$, and $chi_(k^3)((1 2 3)) = 0$.

  (b) For $G = ZZ slash 4 ZZ = lr(chevron.l sigma chevron.r)$ acting on $RR^2$ by $90 degree$ rotation $J = mat(0, -1; 1, 0)$, $chi(e) = op("tr")(I_2) = 2$, $chi(sigma) = op("tr")(J) = 0$, $chi(sigma^2) = op("tr")(-I_2) = -2$, and $chi(sigma^3) = 0$.
] <co4-u5-ex-characters-concrete>

Characters convert direct sums, tensor products, and duals directly into pointwise addition, multiplication, and argument inversion.

#lemma("Characters of standard constructions")[
  For finite-dimensional representations $V$ and $W$ of $G$,

  $
    chi_(V plus.o W) &= chi_V + chi_W, \
    chi_(V times.o W) &= chi_V dot chi_W, \
    chi_(V^*)(g) &= chi_V (g^(-1)).
  $
] <co4-u5-lem-character-formulas>

#proof[
  In a basis adapted to the direct sum $V plus.o W$, $rho_(V plus.o W)(g)$ is block diagonal with blocks $rho_V (g)$ and $rho_W (g)$, so the diagonal entries add and $chi_(V plus.o W) = chi_V + chi_W$. If $(e_i)$ is a basis of $V$ and $(f_k)$ is a basis of $W$, then $(e_i times.o f_k)$ is a basis of $V times.o W$ in which the $(i, k)$-diagonal entry of $rho_V (g) times.o rho_W (g)$ is $(rho_V (g))_(i i) (rho_W (g))_(k k)$; summing over $i$ and $k$ gives

  $
    sum_(i, k) (rho_V (g))_(i i) (rho_W (g))_(k k) = (sum_i (rho_V (g))_(i i))(sum_k (rho_W (g))_(k k)) = chi_V (g) chi_W (g).
  $

  Finally, in dual bases (@co3-proposition-dual-transpose), the matrix of $rho_(V^*)(g) = (rho_V (g^(-1)))^*$ is the transpose of the matrix of $rho_V (g^(-1))$, which has the exact same diagonal entries, so $chi_(V^*)(g) = chi_V (g^(-1))$.
]

For a finite group $G$ over $k = CC$, every $g in G$ satisfies $rho_V (g)^(|G|) = 1_V$, so the minimal polynomial of $rho_V (g)$ divides $x^(|G|) - 1$. Over $CC$ this polynomial splits into distinct linear factors (roots of unity), so by @co3-thm-minimal-polynomial-criterion $rho_V (g)$ is diagonalizable with eigenvalues $zeta_1, dots, zeta_n$ satisfying $|zeta_j| = 1$ (hence $zeta_j^(-1) = overline(zeta_j)$). Taking traces of $rho_V (g)^(-1)$ gives $chi_V (g^(-1)) = sum_j zeta_j^(-1) = sum_j overline(zeta_j) = overline(chi_V (g))$.

Equipping the space of complex functions on $G$ with the normalized Hermitian inner product turns characters of irreducibles into an orthonormal set.

#theorem("Orthogonality of characters")[
  Let $G$ be a finite group and $k = CC$, with the positive definite Hermitian form

  $
    lr(chevron.l  f_1, f_2  chevron.r) = 1 / abs(G) sum_(g in G) f_1 (g) overline(f_2 (g)).
  $

  For finite-dimensional representations $V$ and $W$ of $G$,

  $
    lr(chevron.l  chi_V, chi_W  chevron.r) = dim_CC op("Hom")_G (W, V).
  $
  In particular, if $V$ and $W$ are irreducible, then $lr(chevron.l  chi_V, chi_W  chevron.r)$ is $1$ when $V tilde.equiv W$ and $0$ otherwise.
] <co4-u5-thm-orthogonality>

#proof[
  *Proof strategy.* Compute the trace of the averaging projection $P = (1 slash |G|) sum_(g in G) rho_(V times.o W^*)(g)$ in two ways: on one hand $P$ projects onto the invariant subspace $(V times.o W^*)^G tilde.equiv op("Hom")_G (W, V)$, so its trace equals $dim_CC op("Hom")_G (W, V)$; on the other hand, linearity of the trace and @co4-u5-lem-character-formulas evaluate $op("tr")(P)$ directly as $lr(chevron.l chi_V, chi_W chevron.r)$.

  For any finite-dimensional representation $X$ of $G$, put $P_X = (1 slash |G|) sum_(g in G) rho_X (g)$. Just as in @co4-u5-thm-maschke (applied to the trivial subrepresentation $X^G = {x in X : rho_X (g) x = x "for all" g}$), $P_X$ fixes $X^G$ and maps $X$ into $X^G$, so $P_X^2 = P_X$ and $op("im") P_X = X^G$. Choosing a basis of $op("im") P_X$ together with a basis of $"ker" P_X$ (using $X = op("im") P_X plus.o "ker" P_X$) represents $P_X$ by $mat(I_r, 0; 0, 0)$ where $r = dim_CC X^G$, so $op("tr")(P_X) = dim_CC X^G$.

  Now take $X = V times.o W^*$ and $P = P_X$. Evaluating $op("tr")(P)$ termwise via @co4-u5-lem-character-formulas and $chi_(W^*)(g) = chi_W (g^(-1)) = overline(chi_W (g))$ yields

  $
    op("tr")(P) &= 1 / abs(G) sum_(g in G) chi_(V times.o W^*)(g) = 1 / abs(G) sum_(g in G) chi_V (g) overline(chi_W (g)) = lr(chevron.l chi_V, chi_W chevron.r).
  $

  Finally, the bilinear map $V times W^* -> op("Hom")_CC (W, V)$ sending $(v, f)$ to the map $w |-> f(w) v$ induces a linear map $Phi : V times.o W^* -> op("Hom")_CC (W, V)$ (@co3-def-tensor-product). Choosing bases $(e_a)$ of $V$ and $(w_b)$ of $W$ with dual basis $(f_b)$ of $W^*$, $Phi$ sends the basis $(e_a times.o f_b)$ of $V times.o W^*$ bijectively onto the basis of elementary maps $w_c |-> delta_(b c) e_a$ of $op("Hom")_CC (W, V)$, so $Phi$ is a linear isomorphism. Moreover $Phi$ is $G$-equivariant:
  $
    Phi(rho_V (g) v times.o rho_(W^*)(g) f)(w) = f(rho_W (g)^(-1) w) rho_V (g) v = (g dot Phi(v times.o f))(w).
  $
  Hence $Phi$ restricts to an isomorphism between the $G$-invariants $(V times.o W^*)^G$ and $op("Hom")_CC (W, V)^G = op("Hom")_G (W, V)$ (@co4-u5-def-constructions). Therefore $lr(chevron.l chi_V, chi_W chevron.r) = op("tr")(P) = dim_CC (V times.o W^*)^G = dim_CC op("Hom")_G (W, V)$. When $V$ and $W$ are irreducible, @co4-u5-prop-schur and @co4-u5-cor-schur-scalar make this dimension $1$ if $V tilde.equiv W$ and $0$ otherwise.
]

#example([Decomposing $CC^2$ for $ZZ slash 2 ZZ$ using character inner products])[
  Let $G = ZZ slash 2 ZZ = {e, sigma}$ act on $V = CC^2$ by swapping coordinates. Its character is $chi_V (e) = 2$ and $chi_V (sigma) = op("tr") mat(0, 1; 1, 0) = 0$. Against the trivial character $chi_+(e) = 1, chi_+(sigma) = 1$ and the sign character $chi_-(e) = 1, chi_-(sigma) = -1$, @co4-u5-thm-orthogonality gives $lr(chevron.l chi_V, chi_+ chevron.r) = (1 slash 2)(2 dot 1 + 0 dot 1) = 1$ and $lr(chevron.l chi_V, chi_- chevron.r) = (1 slash 2)(2 dot 1 + 0 dot (-1)) = 1$, reading off $V tilde.equiv V_+ plus.o V_-$ directly without solving eigenvector equations.
] <co4-u5-ex-char-inner-product>

The next corollary establishes that the irreducible characters do not merely sit inside the space of class functions---they span it, giving the exact count of isomorphism classes of irreducibles and proving that characters uniquely determine representations over $CC$.

#corollary("Decomposition into irreducibles")[
  Let $G$ be a finite group. Up to isomorphism there are only finitely many
  finite-dimensional irreducible complex representations $V_1, dots, V_r$ of $G$, each
  occurring in the regular representation $CC[G]$. Their characters
  $chi_(V_1), dots, chi_(V_r)$ form an orthonormal basis of the space of class functions on
  $G$, so $r$ equals the number of conjugacy classes of $G$; and every finite-dimensional
  complex representation $V$ decomposes as
  $
    V tilde.equiv V_1^(plus.o m_1) plus.o dots.c plus.o V_r^(plus.o m_r) quad "with" quad m_i = lr(chevron.l  chi_V, chi_(V_i) chevron.r) = dim_CC op("Hom")_G (V_i, V).
  $
] <co4-u5-cor-decomposition>

#proof[
  *Proof strategy.* First apply @co4-u5-thm-maschke to the finite-dimensional regular
  representation $CC[G]$ to obtain a finite list $V_1, dots, V_r$ of pairwise non-isomorphic
  irreducibles appearing in $CC[G]$, and use @co4-u5-thm-orthogonality with $chi_"reg"$ to
  show that every finite-dimensional irreducible $W$ is isomorphic to one of the $V_i$.
  Decomposing an arbitrary $V$ by @co4-u5-thm-maschke then gives
  $m_i = lr(chevron.l chi_V, chi_(V_i) chevron.r)$. Finally, to prove that the $chi_(V_i)$ span
  all class functions, turn any class function $f$ orthogonal to all $chi_(V_i)$ into a
  central element $a in CC[G]$; by Schur's lemma $a$ acts as a scalar on each $V_i$, and
  orthogonality forces those scalars---and hence $a$ on $CC[G]$---to vanish.

  First, apply @co4-u5-thm-maschke to the regular representation $CC[G]$, which has finite
  dimension $|G|$ (@co4-u5-def-regular): it decomposes into a finite direct sum of
  irreducibles, whose distinct isomorphism classes we denote by $V_1, dots, V_r$. In the
  basis $(e_h)_(h in G)$, $rho_"reg" (e) = 1_(CC[G])$ has trace $|G|$, whereas for $g != e$
  left multiplication satisfies $g h != h$ for every $h in G$, leaving every diagonal entry
  zero; thus $chi_"reg" (e) = |G|$ and $chi_"reg" (g) = 0$ for $g != e$. For *any*
  finite-dimensional irreducible complex representation $W$ of $G$, @co4-u5-thm-orthogonality
  gives
  $
    dim_CC op("Hom")_G (W, CC[G]) = lr(chevron.l chi_"reg", chi_W chevron.r) = 1 / abs(G) dot |G| overline(chi_W (e)) = dim_CC W > 0.
  $
  Hence there exists a nonzero $G$-intertwiner $W -> CC[G]$; composing with projection onto
  the irreducible summands of $CC[G]$ yields a nonzero intertwiner $W -> V_i$ for some $i$,
  so $W tilde.equiv V_i$ by @co4-u5-prop-schur (for a unique $i$, since $V_1, dots, V_r$ are
  pairwise non-isomorphic). Thus $V_1, dots, V_r$ exhaust all finite-dimensional
  irreducibles up to isomorphism.

  Now let $V$ be any finite-dimensional complex representation. By @co4-u5-thm-maschke, $V$
  decomposes as a direct sum of irreducibles, and grouping isomorphic summands gives
  $V tilde.equiv plus.o_(i=1)^r V_i^(plus.o m_i)$ with multiplicities $m_i >= 0$. By
  @co4-u5-lem-character-formulas, $chi_V = sum_(i=1)^r m_i chi_(V_i)$, so taking inner
  products with $chi_(V_j)$ and using the orthonormality of @co4-u5-thm-orthogonality yields
  $lr(chevron.l chi_V, chi_(V_j) chevron.r) = m_j = dim_CC op("Hom")_G (V_j, V)$ (and for
  $V = CC[G]$ each $V_i$ occurs with multiplicity
  $lr(chevron.l chi_"reg", chi_(V_i) chevron.r) = dim_CC V_i >= 1$).

  To show that the $chi_(V_i)$ span the space of class functions, let $f : G -> CC$ be a class function orthogonal to every $chi_(V_i)$ and put

  $
    a = sum_(g in G) f(g^(-1)) g in CC[G].
  $

  This element $a$ is central in $CC[G]$: for any $h in G$, $h a h^(-1) = sum_(g in G) f(g^(-1)) h g h^(-1) = sum_(y in G) f(h^(-1) y^(-1) h) y = a$ because $f$ is constant on conjugacy classes. Hence for every representation $X$, $rho_X (a)$ commutes with all $rho_X (h)$ and is therefore an intertwiner. On each irreducible $V_i$, @co4-u5-cor-schur-scalar gives $rho_(V_i)(a) = lambda_i 1_(V_i)$, and taking traces yields

  $
    lambda_i dim_CC V_i &= op("tr")(rho_(V_i)(a)) = sum_(g in G) f(g^(-1)) chi_(V_i)(g) = sum_(g in G) f(g) chi_(V_i)(g^(-1)) = |G| lr(chevron.l  f, chi_(V_i) chevron.r) = 0,
  $
  so $lambda_i = 0$ (since $dim_CC V_i >= 1$). By @co4-u5-thm-maschke, $CC[G]$ is a direct sum of copies of the $V_i$, so $a$ acts as zero on $CC[G]$. Evaluating on $1 = e in CC[G]$ gives $a = a dot e = 0$, so every coefficient $f(g^(-1))$ vanishes and $f = 0$. Because the indicator functions of the conjugacy classes form a basis of the space of class functions, the dimension of that space---the number of conjugacy classes---equals the size $r$ of the orthonormal basis $(chi_(V_1), dots, chi_(V_r))$.
]

#remark("Characteristic zero is a hypothesis")[
  The averaging proof of orthogonality divides by $|G|$. The spanning proof separately uses $dim_CC V_i != 0$ to conclude $lambda_i = 0$ from $lambda_i dim_CC V_i = 0$. Both scalars are nonzero over $CC$. In characteristic $p$ dividing $|G|$ it fails: for $G = ZZ slash p ZZ$ over $FF_p$ every irreducible is trivial (@co4-u5-ex-maschke-charp), so there is one irreducible character but $p$ conjugacy classes, and $1 slash |G|$ does not exist in $k$.
]

== Worked Example: the Character Table of $S_3$ <co4-u5-sec-s3>

The simplest nonabelian finite group, $S_3$ (order $6$), has three conjugacy classes and therefore three irreducible complex representations. Using @co4-u5-thm-orthogonality and @co4-u5-cor-decomposition we compute its full character table directly from the permutation representation.

#example([The character table of $S_3$])[
  The conjugacy classes of $S_3$ are $e$, the three transpositions, and the two three-cycles. The irreducible representations are the trivial $V_+$, the sign $V_-$, and the standard representation

  $
    V_"std" = {(x_1, x_2, x_3) in CC^3 : x_1 + x_2 + x_3 = 0}
  $

  with permuted coordinates. On $CC^3$ a transposition fixes one basis vector and swaps two, so has trace $1$, while a three-cycle fixes none and has trace $0$ (@co4-u5-ex-characters-concrete). Since $CC^3 = V_+ plus.o V_"std"$ (@co4-u5-ex-s3-char3), the standard character is the permutation character minus $1$, namely $(2, 0, -1)$:

  #table(
    columns: (auto, auto, auto, auto),
    inset: 5pt,
    align: (left, center, center, center),
    table.header([$S_3$], [$e$], [$(1 2)$], [$(1 2 3)$]),
    [class size], [$1$], [$3$], [$2$],
    [$chi_+$], [$1$], [$1$], [$1$],
    [$chi_-$], [$1$], [$-1$], [$1$],
    [$chi_"std"$], [$2$], [$0$], [$-1$],
  )

  The rows are orthonormal; for example

  $
    lr(chevron.l  chi_"std", chi_"std" chevron.r) &= (1 slash 6)(2^2 + 3 dot 0^2 + 2 dot (-1)^2) = 1,
  $

  which proves $V_"std"$ irreducible (if $V_"std"$ split into $m$ irreducibles, $lr(chevron.l chi_"std", chi_"std" chevron.r) = sum m_i^2 >= 2$), and the one-dimensional representations are irreducible trivially. With three conjugacy classes and three orthonormal characters, @co4-u5-cor-decomposition guarantees that the table is complete.

  The regular representation has character $chi_"reg" (e) = 6$ and $chi_"reg" (g) = 0$ for $g != e$, since left multiplication by $g != e$ permutes the basis $S_3$ without fixed points. Hence

  $
    m_i = lr(chevron.l  chi_"reg", chi_i  chevron.r) = 1 / 6 dot 6 dot chi_i (e) = dim_CC V_i,
  $
  so $CC[S_3] tilde.equiv V_+ plus.o V_- plus.o V_"std"^(plus.o 2)$, of dimension $1 + 1 + 2 + 2 = 6$, and $|G| = 1^2 + 1^2 + 2^2 = 6$. Also $chi_(CC^3) = (3, 1, 0) = chi_+ + chi_"std"$, so $CC^3 tilde.equiv V_+ plus.o V_"std"$, and $chi_"std"^2 = (4, 0, 1)$ has inner product $1$ with each row, so $V_"std" times.o V_"std" tilde.equiv V_+ plus.o V_- plus.o V_"std"$.
] <co4-u5-ex-s3-table>

== Small Groups: $ZZ slash n ZZ$ and $Q_8$ <co4-u5-sec-small-groups>

We apply the same character-orthogonality toolkit to two contrasting finite groups of small order: the abelian cyclic groups $ZZ slash n ZZ$ and the nonabelian quaternion group $Q_8$.

#example("Cyclic groups")[
  Let $n >= 1$, $G = ZZ slash n ZZ = lr(chevron.l  sigma  chevron.r)$ and $zeta = exp(2 pi i slash n)$. For each $k in {0, 1, dots, n - 1}$ the formula $rho_k (sigma^m) = zeta^(k m)$ defines a one-dimensional complex representation; by @co4-u5-ex-abelian-irreps every irreducible complex representation of an abelian group is one-dimensional, hence is determined by $rho(sigma) in CC^times$ satisfying $rho(sigma)^n = 1$, and so equals one of these $n$ representations. The characters $chi_k (sigma^m) = zeta^(k m)$ are orthonormal, and $CC[ZZ slash n ZZ] tilde.equiv chi_0 plus.o chi_1 plus.o dots.c plus.o chi_(n-1)$ with each character once, as multiplicity $= dim = 1$ requires.

  For $n >= 3$, rotation of $RR^2$ through $2 pi slash n$ is irreducible over $RR$: a one-dimensional invariant subspace would be a real eigenline, and such a rotation has no real eigenvector. Complexifying, it splits as $CC times.o_RR RR^2 tilde.equiv chi_1 plus.o chi_(n-1)$, and the trace of the real operator is $2 cos(2 pi m slash n)$. For $n = 1, 2$ there are real eigenlines and the representation is a sum of two one-dimensional ones.
] <co4-u5-ex-cyclic>

#example([The quaternion group $Q_8$])[
  Let

  $
    Q_8 = {plus.minus 1, plus.minus i, plus.minus j, plus.minus k}
  $

  with $i^2 = j^2 = k^2 = i j k = -1$. Its conjugacy classes are ${1}$, ${-1}$, ${plus.minus i}$, ${plus.minus j}$, ${plus.minus k}$. The quotient $Q_8 slash {plus.minus 1} tilde.equiv ZZ slash 2 ZZ times ZZ slash 2 ZZ$ is abelian, so there are four one-dimensional characters, distinguished by the signs of $i$ and $j$. The fifth irreducible is

  $
    rho_2 (i) &= mat(i, 0; 0, -i), \
    rho_2 (j) &= mat(0, 1; -1, 0), \
    rho_2 (k) &= mat(0, i; i, 0),
  $
  the restriction of the defining representation of $op("SU")(2)$ on $CC^2$; its character is $(2, -2, 0, 0, 0)$ and the table is

  #table(
    columns: (auto, auto, auto, auto, auto, auto),
    inset: 5pt,
    align: (left, center, center, center, center, center),
    table.header([$Q_8$], [$1$], [$-1$], [$i$], [$j$], [$k$]),
    [class size], [$1$], [$1$], [$2$], [$2$], [$2$],
    [$chi_(++)$], [$1$], [$1$], [$1$], [$1$], [$1$],
    [$chi_(+-)$], [$1$], [$1$], [$1$], [$-1$], [$-1$],
    [$chi_(-+)$], [$1$], [$1$], [$-1$], [$1$], [$-1$],
    [$chi_(--)$], [$1$], [$1$], [$-1$], [$-1$], [$1$],
    [$chi_2$], [$2$], [$-2$], [$0$], [$0$], [$0$],
  )

  The rows are orthonormal, for instance $lr(chevron.l  chi_2, chi_2  chevron.r) = (1 slash 8)(2^2 + (-2)^2) = 1$, so $rho_2$ is irreducible. Hence

  $
    CC[Q_8] tilde.equiv chi_(++) plus.o chi_(+-) plus.o chi_(-+) plus.o chi_(--) plus.o rho_2^(plus.o 2),
  $

  of dimension $1 + 1 + 1 + 1 + 4 = 8$. The representation $rho_2$ is _quaternionic_: there is an equivariant conjugate-linear map $J$ with $J^2 = -1$, namely $J(z_1, z_2) = (-i overline(z_2), i overline(z_1))$. This does not contradict Schur's lemma, which concerns complex-linear intertwiners; the complex-linear endomorphism ring of $rho_2$ is $CC$.
] <co4-u5-ex-q8>

== Connections and Outlook <co4-u5-sec-connections>

*Part II.* A group is a one-object category $bold(B)G$, and @co4-u5-prop-descriptions says that representations are functors $bold(B)G -> op("Vect")_k$ while intertwiners are natural transformations. Thus $op("Rep")_k (G) = [bold(B)G, op("Vect")_k]$ is a functor category, and Part II applies: sums and tensor products are built objectwise. #note-ref(<p5-note-categorical>, [Part V's Extended Note on categorical interpretations]) develops this dictionary.

*Part IV and homological algebra.* The group algebra $k[G]$ is a ring and a representation is a module over it; Maschke says that for finite $G$ in coprime characteristic it is semisimple, so all modules are projective and injective. When $|G| = 0$ in $k$ the category has extensions, measured by the derived functors of #note-ref(<p5-note-derived>, [Part V's Extended Note "Derived Functors, Ext, Tor and Spectral Sequences"]): group cohomology is $op("Ext")_(k[G])^bullet (k, -)$.

*This chapter and Part IX.* For a Lie group, a representation must be continuous or smooth in $(g, v)$; abstract homomorphisms to $op("GL")(V)$ ignore the manifold structure. Compact Lie groups retain complete reducibility via Haar averaging, whereas non-compact Lie groups admit infinite-dimensional irreducible smooth representations. The $op("sl")(2)$ structure of Etingof #("\u{00A7}")2.15 recurs for $op("SU")(2)$ and its Lie algebra; #part-ref(<co4-unit-connections>, [Part IX Chapter 9, "Connecting the Structures: Comparison and Formalization"]) and #note-ref(<p5-note-lie-reps>, [Part IX's Extended Note on Lie-group representations]) develop those cases.

Returning to the three questions from the opening: Maschke's averaging operator splits every finite-dimensional representation into irreducibles whenever $G$ is finite and $op("char") k divides.not |G|$ (failing cleanly for $ZZ$ or when $p | |G|$); Schur's lemma forces intertwiners between irreducibles to be zero or invertible and reduces endomorphisms of finite-dimensional irreducibles over $CC$ to scalars; and taking traces produces characters whose inner products read off irreducible multiplicities from conjugacy-class tables---exporting finite-group representations and Schur/Maschke directly to Part IX's Lie-group and structural synthesis.

#key-idea[
  A representation of $G$ over $k$ is equivalently a homomorphism $G -> op("GL")_k (V)$, a left $k[G]$-module, or a functor $bold(B) G -> op("Vect")_k$. In this linear category, *Schur's lemma* makes $op("End")_G (V)$ a division ring for irreducible $V$ ($tilde.equiv k$ if $V$ is finite-dimensional and $k$ is algebraically closed), *Maschke's theorem* splits every finite-dimensional representation into irreducibles when $G$ is finite and $op("char") k divides.not |G|$, and over $CC$ the irreducible characters form an orthonormal basis of class functions, computing multiplicities by $m_i = lr(chevron.l chi_V, chi_(V_i) chevron.r)$.
]

#reference-note[
  Group algebras, representations, intertwiners, Schur's lemma, Maschke's theorem, character orthogonality, and character tables for $S_3$, cyclic groups, and $Q_8$ follow Pavel Etingof et al., *Introduction to Representation Theory* (AMS, 2011), #("\u{00A7}")#("\u{00A7}")2.1--2.3, #("\u{00A7}")2.15, #("\u{00A7}")#("\u{00A7}")3.1--3.2, #("\u{00A7}")#("\u{00A7}")4.1--4.2, #("\u{00A7}")4.5, and #("\u{00A7}")4.8. Categorical functor formulations and continuous/Lie-group extensions connect to #note-ref(<p5-note-categorical>, [Part V's Extended Note on categorical interpretations]) and #part-ref(<co4-unit-connections>, [Part IX Chapter 9, "Connecting the Structures: Comparison and Formalization"]).
]

== Exercises <co4-u5-sec-exercises>

#exercise([Three descriptions on $ZZ slash 2 ZZ$ (foundational)])[
  Let $G = ZZ slash 2 ZZ = {e, sigma}$, $k$ a field and $V = k^2$ with $rho(sigma)(x, y) = (y, x)$. (a) Write out the multiplication in $k[G]$ and the module structure, including $(a e + b sigma) dot (x, y)$. (b) Describe the functor $bold(B)G -> op("Vect")_k$ and verify the functor laws. (c) Find all subrepresentations and decompose $V$, stating the hypothesis on $k$ that you use. (d) What happens when $op("char") k = 2$? Identify the subrepresentation with no invariant complement.
] <co4-u5-exer-module-dictionary>

#exercise("Intertwiners and subrepresentations")[
  Let $V, W$ be representations of $G$ and $phi : V -> W$ an intertwiner. (a) Show that $op("Hom")_G (V, W)$ is a $k$-linear subspace of $op("Hom")_k (V, W)$. (b) Show that $op("ker") phi$ and $op("im") phi$ are subrepresentations. (c) Show that $op("Hom")_G (k, V) tilde.equiv V^G$ canonically. (d) Deduce that if $V$ is irreducible and nonzero, then $V^G$ is $V$ or $0$.
] <co4-u5-exer-intertwiners>

#exercise([Schur's lemma over $RR$ (foundational)])[
  Let $G = ZZ slash 4 ZZ = lr(chevron.l  sigma  chevron.r)$ act on $V = RR^2$ by $rho(sigma) = J = mat(0, -1; 1, 0)$. (a) Show that $V$ has no one-dimensional subrepresentation, so it is irreducible over $RR$. (b) Compute $op("End")_(RR[G])(V)$ and show it is isomorphic to $CC$, not $RR$. (c) Complexify and show $CC times.o_RR V tilde.equiv chi_1 plus.o chi_3$ for $chi_k (sigma^m) = i^(k m)$. (d) Which hypothesis of @co4-u5-cor-schur-scalar fails?
] <co4-u5-exer-schur-real>

#exercise([Maschke fails in characteristic $p$])[
  Let $p$ be prime, $k = FF_p$, $G = lr(chevron.l  sigma  chevron.r) tilde.equiv ZZ slash p ZZ$ and $V = k^2$ with $rho(sigma) = mat(1, 1; 0, 1)$. (a) Verify that $rho$ is well defined. (b) Show that the invariant line $k e_1$ has no invariant complement. (c) Show that $(t - 1)$ is the unique nilpotent maximal ideal of $k[G] tilde.equiv k[t] slash ((t - 1)^p)$ and deduce that $k[G]$ is not semisimple. (d) Find every irreducible representation of $G$ over $k$ and compare their number with the number of conjugacy classes.
] <co4-u5-exer-maschke-charp>

#exercise("Tensor square of the standard representation")[
  For $S_3$ use the table of @co4-u5-ex-s3-table. (a) Compute $chi_"std"^2$ and decompose $V_"std" times.o V_"std"$. (b) Compute the characters of the symmetric square $op("Sym")^2 V_"std"$ and the exterior square $Lambda^2 V_"std"$ using

  $
    chi_(op("Sym")^2 V)(g) = (chi_V (g)^2 + chi_V (g^2)) slash 2
  $

  and $chi_(Lambda^2 V)(g) = (chi_V (g)^2 - chi_V (g^2)) slash 2$, and identify each as a direct sum of irreducibles. (c) Check that the dimensions add up.
] <co4-u5-exer-tensor-s3>

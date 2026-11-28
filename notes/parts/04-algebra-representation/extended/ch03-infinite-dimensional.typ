#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, proof, proof-sketch, reference-note, solution
#import "/notes/parts/04-algebra-representation/lib.typ": reading-guide

= Infinite-Dimensional Linear Algebra <ext3D>

Removing finite dimension separates the results of Chapters 3 and 4 along a sharp boundary. Existence of bases (via Zorn's lemma), subspace complements, and cardinal rank--nullity survive, whereas counting arguments fail. In infinite dimension, the algebraic dual $V^*$ has strictly larger dimension than $V$, and an injective endomorphism need not be surjective. Likewise, an operator on a complex space need not have an eigenvalue, and a linear functional on a normed space need not be continuous.

Relative to Axler 2C and 5A--5B, each failure below isolates the step that required finiteness or the choice principle replacing finite induction, and identifies the bounded-operator or continuous-dual formulation from functional analysis that restores an analogue.

== Hamel bases and Zorn's lemma <ext3D-sec-bases>

Let $K$ be a field and $V$ a $K$-vector space, with no hypothesis of finite dimension. The definitions of linear independence, span and basis of @co3-def-basis do not mention finiteness, so they apply verbatim; a basis of an infinite-dimensional space is called a *Hamel basis* to distinguish it from the analytic notions of the next sections. Whereas @co3-prop-basis-exists extracts a finite basis from a finite spanning set, without finite generation existence uses Zorn's lemma and extends any linearly independent subset.

#theorem("Every vector space has a basis")[
  Let $V$ be a $K$-vector space. Then $V$ has a basis. More precisely, every linearly independent subset of $V$ is contained in a basis.
] <ext3D-thm-basis-exists>

#proof[
  Fix a linearly independent set $I subset.eq V$ and let $P$ be the set of linearly independent subsets of $V$ containing $I$, partially ordered by inclusion. The empty chain has upper bound $I in P$. If $C subset.eq P$ is a nonempty chain, its union $U$ contains $I$ and is linearly independent: a finite subset of $U$ lies in one member of $C$, since finitely many members of a chain have a largest member. Hence $U in P$ is an upper bound for $C$, and Zorn's lemma produces a maximal element $B in P$.

  If some $v in V$ were not in $"span"(B)$, then $B union {v}$ would be linearly independent: a relation of the form
  $
    c v + sum_i c_i b_i = 0
  $
  with $c != 0$ would put $v$ in the span of $B$, and with $c = 0$ it would contradict the independence of $B$. That contradicts maximality, so $"span"(B) = V$ and $B$ is a basis containing $I$.
] <ext3D-proof-basis-exists>

#corollary("Independent sets extend, subspaces are complemented")[
  Let $V$ be a $K$-vector space and $U subset.eq V$ a subspace. Then $U$ has a basis, every basis of $U$ extends to a basis of $V$, and there is a subspace $W subset.eq V$ with $V = U plus.o W$.
] <ext3D-cor-complement>

#proof[
  A basis $C$ of $U$ is a linearly independent subset of $V$, so @ext3D-thm-basis-exists extends it to a basis $B$ of $V$. Let $S$ be the set of elements of $B$ that are not in $C$, and $W = "span"(S)$. Every element of $B$ lies in $U + W$, so $V = U + W$; and a relation $u + w = 0$ with $u in U$, $w in W$ is a finite linear relation among distinct elements of $B$, so $u = w = 0$. Hence the sum is direct.
]

This removes the finite-generation and finite-dimensionality hypotheses from
@co3-prop-extend-to-basis and @co3-prop-subspace-complement.

#example("Bases one can and cannot write down")[
  (a) The polynomials $1, x, x^2, dots$ form a basis of $K [x]$ over $K$: they span by definition of a polynomial, and a polynomial has a unique expression as a finite sum. So $K [x]$ has a countable basis, and it is the standard example of an infinite-dimensional space in which every computation is explicit. The differentiation operator of @ext3D-sec-matrices has an equally explicit matrix in this basis.

  (b) $RR$ as a vector space over $QQ$ has a basis, by @ext3D-thm-basis-exists, but the Zorn's lemma proof does not specify its elements. The basis is uncountable by @ext3D-ex-dimension-r, and it may contain $1$, since ${1}$ extends to a basis by @ext3D-thm-basis-exists. This is a Hamel basis: a basis in the algebraic sense, with finite linear combinations only.

  (c) The set ${1, x, x^2, dots}$ is linearly independent in the space of all functions $RR -> RR$, so it extends to a basis of that space by @ext3D-cor-complement. The extension is again not explicit.
] <ext3D-ex-bases>

#remark("The axiom of choice is not an oversight")[
  @ext3D-thm-basis-exists is equivalent to the axiom of choice over Zermelo--Fraenkel set theory: Blass proved that the statement "every vector space has a basis" implies the axiom of choice, and the Zorn's lemma argument above gives the converse. So the existence of Hamel bases is not a theorem of ordinary mathematics without choice, and no constructive substitute exists in general. When a space has an explicit basis, as in @ext3D-ex-bases (a), no choice is used and the basis is effective.
] <ext3D-rem-ac>

== Dimension as a cardinal <ext3D-sec-dimension>

For finite-dimensional spaces Chapter 3 proved by Steinitz exchange that any two bases have the same number of elements (@co3-cor-bases-same-size), making finite dimension well defined (@co3-def-dimension). For arbitrary spaces the statement remains true as an equality of cardinals.

#lemma("The cardinality of an infinite-dimensional space")[
  Let $W$ be an infinite-dimensional $K$-vector space. Then
  $ |W| = max(|K|, dim W), $
  where $dim W$ is the cardinality of a basis and $|X|$ denotes the cardinality of a set $X$.
] <ext3D-lem-cardinality>

#proof-sketch[
  *The easy inequalities.* For $w != 0$ the set $K w$ has cardinality $|K|$ and lies in $W$, so $|K| <= |W|$; a basis is a subset of $W$, so $dim W <= |W|$.

  *The upper bound.* Let $B$ be a basis of $W$ with $|B| = dim W$. Each element of $W$ is a finite linear combination of elements of $B$ with coefficients in $K$, and the expression is unique, so $w |-> {(c_i, b_i) : c_i != 0}$ is an injection from $W$ into the set of finite subsets of $K times B$. The set of all finite subsets of an infinite set has the same cardinality as that set, and $|K times B| = max(|K|, |B|)$ because $B$ is infinite and $K$ is nonempty, so $|W| <= max(|K|, dim W)$. Combining the two bounds gives the equality. The cardinal arithmetic used is standard: the set of all finite subsets of an infinite set $X$ has cardinality $|X|$, and $|X times Y| = max(|X|, |Y|)$ when $X$ is infinite and $Y$ is nonempty.
] <ext3D-proof-cardinality>

#theorem("Any two bases have the same cardinality")[
  Let $V$ be a $K$-vector space and let $B, B'$ be bases of $V$. Then $|B| = |B'|$, and the common cardinality is the *dimension* $dim_K V$.
] <ext3D-thm-dimension>

#proof[
  If one of the bases is finite, then $V$ is finitely generated and #part-ref(<co3-thm-steinitz>, [the Steinitz exchange theorem]) gives that the other is finite with the same number of elements. Otherwise both $B$ and $B'$ are infinite. Express each $b in B$ as a finite linear combination of elements of $B'$, and let $S_b subset.eq B'$ be the finite set of basis elements with nonzero coefficients. Then
  $
    S = union.big_(b in B) S_b
  $
  spans $B$, hence spans $V$. Because $B'$ is linearly independent, no element of $B'$ can lie in the span of the others, so $S = B'$. Since each $S_b$ is finite and $B$ is infinite,
  $ |B'| = |union.big_(b in B) S_b| <= max(aleph_0, |B|) = |B|. $
  Interchanging $B$ and $B'$ gives $|B| <= |B'|$, so $|B| = |B'|$.
] <ext3D-proof-dimension>

#example([The dimension of $RR$ over $QQ$])[
  Every finite-dimensional $QQ$-vector space $QQ^n$ is countable, whereas $|RR| = 2^(aleph_0) > aleph_0$; hence $RR$ is infinite-dimensional over $QQ$. Putting $d = dim_QQ RR$, @ext3D-lem-cardinality gives $2^(aleph_0) = |RR| = max(aleph_0, d)$, so $d = 2^(aleph_0)$: the Hamel basis of @ext3D-ex-bases (b) is uncountable, of the cardinality of the continuum. The same argument shows that $dim_QQ CC = 2^(aleph_0)$ and, more generally, that for any *infinite-dimensional* $K$-vector space $V$ with $|V| > |K|$, @ext3D-lem-cardinality forces $dim_K V = |V|$ (whereas $|V| = |K|$ gives only $dim_K V <= |K|$, and invariance of $dim_K V$ relies on @ext3D-thm-dimension). The infinite-dimensional hypothesis is essential: in finite dimension, $V = FF_2^2$ satisfies $|V| = 4 > 2 = |FF_2|$, yet $dim_(FF_2) V = 2$.
] <ext3D-ex-dimension-r>

== The dual of an infinite-dimensional space <ext3D-sec-dual>

Let $V^* = op("Hom")_K (V, K)$ be the *algebraic dual*: all linear functionals, with no continuity required. In finite dimension Chapter 3 proved $dim V^* = dim V$ by exhibiting a dual basis. In infinite dimension the coordinate functionals no longer form a basis of $V^*$, and the failure is quantitative.

#lemma("Two independent families in the dual")[
  Let $V$ be infinite-dimensional with basis $B$.
  (a) The coordinate functionals $phi_b$, defined by $phi_b (b) = 1$ and $phi_b (b') = 0$ for $b' != b$, are linearly independent.
  (b) The cardinality of $K$ is at most $dim V^*$.
] <ext3D-lem-dual-independent>

#proof[
  (a) A finite relation
  $
    sum_i c_i phi_(b_i) = 0
  $
  evaluated at $b_j$ gives $c_j = 0$.

  (b) Because $V$ is infinite-dimensional, $B$ contains a countably infinite subset $b_0, b_1, b_2, dots$. For $c in K$ define $psi_c$ on the basis by $psi_c (b_n) = c^n$ for $n >= 0$ and $psi_c (b) = 0$ for the remaining $b in B$. Since a linear map is determined by its values on a basis (@co3-thm-dual-basis in finite dimension, and by the same argument in general), this defines a functional. If
  $
    sum_(r=1)^n a_r psi_(c_r) = 0
  $
  with distinct $c_r$, evaluating at $b_0, dots, b_(n - 1)$ gives n linear equations whose matrix has $(j, r)$ entry $c_r^j$; the matrix is Vandermonde, and its determinant is $product_(r < s) (c_s - c_r) != 0$, so every $a_r = 0$. The functionals $psi_c$ are therefore independent, and they are indexed by $K$; an independent set in a vector space has cardinality at most the dimension, so $|K| <= dim V^*$.
]

#theorem("The dual is strictly larger")[
  Let $V$ be an infinite-dimensional $K$-vector space. Then $dim V^* > dim V$.
] <ext3D-thm-dual-larger>

#proof[
  *Step 1: $V^*$ is infinite-dimensional.* By @ext3D-lem-dual-independent (a) it has an infinite independent set.

  *Step 2: $dim V^* = |V^*|$.* Apply @ext3D-lem-cardinality to the infinite-dimensional space $V^*$: $|V^*| = max(|K|, dim V^*)$, and $|K| <= dim V^*$ by @ext3D-lem-dual-independent (b), so $|V^*| = dim V^*$.

  *Step 3: $|V^*| > dim V$.* A functional is determined by its values on a basis $B$, and those values are arbitrary, so as a set $V^*$ is in bijection with the set of all functions $B -> K$. Since $|K| >= 2$, the set of functions $B -> K$ contains a copy of the set of functions $B -> {0, 1}$, which is in bijection with the power set of $B$. Hence $|V^*| >= |P (B)|$, and Cantor's diagonal argument gives $|P (B)| > |B| = dim V$ because $B$ is infinite. So $dim V^* = |V^*| > dim V$.
] <ext3D-proof-dual-larger>

#corollary("No duality in infinite dimension")[
  Let $V$ be infinite-dimensional. Then $V$ and $V^*$ are not isomorphic, and the natural map $V -> V^(ast ast)$, $v |-> (phi |-> phi (v))$, is injective but not surjective.
] <ext3D-cor-no-duality>

#proof[
  Non-isomorphism is @ext3D-thm-dual-larger, since isomorphic spaces have equal dimension. For the natural map, injectivity is the statement that for $v != 0$ there is a functional with $phi (v) != 0$, which follows from extending $v$ to a basis and setting $phi (v) = 1$. Surjectivity fails because iterating the theorem gives $dim V^(ast ast) > dim V^* > dim V$, so the image, of dimension $dim V$, is a proper subspace. Concretely, applying the theorem to $V^*$ produces a functional on $V^*$ that is not evaluation at any vector of $V$.
] <ext3D-proof-no-duality>

The coordinate functionals of @ext3D-lem-dual-independent (a) span only the finite-support part of $V^*$: a functional $sum_i c_i phi_(b_i)$ over a finite set is nonzero at finitely many basis elements. The span of the coordinate functionals is therefore a proper subspace of $V^*$ as soon as $B$ is infinite, which is another way to see that there is no dual basis. It is exactly the subspace of functionals of finite support, isomorphic to $V$ itself, and the strict inclusion of that subspace in $V^*$ is the infinite-dimensional shadow of the equality $dim V^* = dim V$.

== Annihilators and the dual correspondence <ext3D-sec-annihilators>

In finite dimension the annihilator correspondence between subspaces of $V$ and $V^*$ is an inclusion-reversing bijection. In infinite dimension $W |-> W degree$ is still order-reversing and injective, but it is not onto. The pairing tests functionals in $V^*$ only against evaluations by vectors of $V$, not against all of $V^(ast ast)$.

#definition("Annihilator")[
  Let $W subset.eq V$ be a subspace. Its *annihilator* is $W degree = {phi in V^* : phi (w) = 0 "for all" w in W}$. For a subspace $M subset.eq V^*$ the annihilator is $M degree = {v in V : phi (v) = 0 "for all" phi in M}$. Both are subspaces, and the two definitions are the two directions of the pairing $V^* times V -> K$.
] <ext3D-def-annihilator>

#proposition("Properties of annihilators")[
  (a) $W subset.eq W degree degree$ and $M subset.eq M degree degree$; in fact $W = W degree degree$.

  (b) $W |-> W degree$ is order-reversing and injective: $W subset.eq W'$ implies $W'degree subset.eq W degree$, and $W degree = W'degree$ implies $W = W'$.

  (c) If $V$ is finite-dimensional, $dim W + dim W degree = dim V$, and $W |-> W degree$ is a bijection between subspaces of $V$ and subspaces of $V^*$.
] <ext3D-prop-annihilators>

#proof[
  (a) Both inclusions follow from the definitions. For the reverse inclusion $W degree degree subset.eq W$, let $v in V$ with $v in.not W$. Adjoining $v$ to a basis of $W$ gives a linearly independent set, which extends to a basis of $V$ by @ext3D-thm-basis-exists. A functional taking value $1$ at $v$ and value $0$ on the other basis vectors lies in $W degree$, so $v$ does not lie in $W degree degree$.

  (b) If $W subset.eq W'$ then a functional vanishing on $W'$ vanishes on $W$, giving the inclusion; if $W degree = W'degree$ and $W != W'$, say $W$ is not contained in $W'$, then an element $w in W without W'$ gives a functional in $W'degree$ that is nonzero at $w$, hence not in $W degree$, a contradiction.

  (c) Restriction $V^* -> W^*$, $phi |-> phi|_W$, is surjective: a functional on $W$ extends to $V$ by setting it equal to $0$ on the vectors added to a basis of $W$. Its kernel is $W degree$, so $V^* slash W degree tilde.equiv W^*$. Taking dimensions over $K$ and using @co3-thm-dual-basis gives $dim V = dim V^* = dim W + dim W degree$.

  Now let $M subset.eq V^*$ be a subspace. In finite dimension evaluation identifies $V$ with $V^(ast ast)$: it is injective, and the dimensions are equal. Thus the same dimension formula, applied to $M$ inside $V^*$, gives $dim M degree = dim V - dim M$. Applying the formula again gives $dim M degree degree = dim M$. Since $M subset.eq M degree degree$ by (a), we have $M = (M degree) degree$, proving surjectivity. Injectivity was established in (b).
]

#example("A subspace of the dual that is not an annihilator")[
  Let $V = K^((NN))$ with basis $e_0, e_1, dots$ and let $M subset.eq V^*$ be the span of the coordinate functionals $phi_n$. Then $M$ is the space of functionals of finite support, so $M != V^*$: the functional with $psi (e_n) = 1$ for every $n$ is not a finite linear combination of the $phi_n$. Now $M degree = {v : phi_n (v) = 0 "for all" n} = 0$, because a vector with all coordinates zero is zero. Hence $M degree degree = 0 degree = V^* != M$, so $M$ is not of the form $W degree$: the map $W |-> W degree$ of @ext3D-prop-annihilators is not surjective. Notice that the failure is not small: $dim M = aleph_0 = dim V$, while $dim V^* > aleph_0$ by @ext3D-thm-dual-larger, so the correspondence can miss subspaces as large as $V$.
] <ext3D-ex-not-annihilator>

== Infinite matrices and discontinuous maps <ext3D-sec-matrices>

Generalizing the finite-basis matrix of @co3-def-matrix, a linear map $T : V -> W$ between spaces with bases $B, C$ is still determined by its values on $B$, and the matrix still records the coordinates of $T b$ in $C$. The difference is that each column is now a function $C -> K$ with finite support, while a row may contain infinitely many nonzero entries.

#definition("Infinite matrix of an operator")[
  Let $V$ be a $K$-vector space with basis $B = (b_i)_(i in I)$ and $T : V -> V$ linear. The *matrix* of $T$ in the basis $B$ is the family $(a_(i j))_(i, j in I)$ defined by
  $
    T b_j = sum_i a_(i j) b_i,
  $
  where for each fixed $j$ only finitely many $a_(i j)$ are nonzero. Such a family is *column-finite*.
] <ext3D-def-infinite-matrix>

#example("Differentiation and the shift")[
  (a) Let $V = K [x]$ with basis $1, x, x^2, dots$ and let $D$ be formal differentiation. Then $D (x^j) = j x^(j - 1)$, so the matrix has entries $a_(i j) = j$ when $i = j - 1$ and $0$ otherwise: the infinite matrix with the natural numbers on the superdiagonal (just above the diagonal). Every column is finite, and the matrix is the infinite analogue of a nilpotent matrix, since $D$ lowers degree.

  (b) Let $V = K^((NN))$, the space of sequences with finite support, with basis $e_0, e_1, dots$, and let $S$ be the right shift $S (e_n) = e_(n + 1)$. Its matrix has $1$ on the subdiagonal (just below the diagonal) and $0$ elsewhere. In this basis, multiplication of two such matrices is the formal sum $sum_i b_(k i) a_(i j)$, which is finite for each pair $(k, j)$ precisely because the matrix of $T$ is column-finite, so the associative law of @co3-prop-matrix-composite still holds for column-finite matrices. What fails is invertibility: the shift has a left inverse given by deleting the first coordinate, but no right inverse, and no finite matrix can exhibit that behavior.
] <ext3D-ex-infinite-matrices>

For these algebraic matrices the entry sums in every product are still finite. What changes in infinite dimension is that a left inverse need not be a right inverse.

#proposition("Injectivity does not imply surjectivity")[
  Let $V$ be a $K$-vector space and $T : V -> V$ linear. If $V$ is finite-dimensional, then $T$ is injective if and only if it is surjective. If $V$ is infinite-dimensional, there are injective non-surjective operators and surjective non-injective operators.
] <ext3D-prop-injective-surjective>

#proof[
  In finite dimension this is @co3-thm-rank-nullity. For an arbitrary infinite-dimensional $V$, choose a countably infinite subset $e_0, e_1, dots$ of a basis and use the shifts on its span, acting by the identity on the span of the remaining basis vectors. The right shift is injective but misses $e_0$, and the left shift $L (e_0) = 0$, $L (e_(n + 1)) = e_n$ is surjective but has nonzero kernel.

  The right shift on $K [x]$ is multiplication by $x$. Its image $x K [x]$ has a complement as a vector space but not as a $K [x]$-module: a module complement would be isomorphic to $K [x] slash (x)$, hence annihilated by $x$, and no nonzero element of $K [x]$ is annihilated by $x$.
]

Linear maps between infinite-dimensional spaces with a norm present a further failure, which is the reason analysis replaces the algebraic dual by the continuous one.

#proposition("A linear map need not be continuous")[
  Let $(V, norm(dot))$ be an infinite-dimensional normed vector space over $RR$ or $CC$ and $K$ the field of scalars. Then there is a linear functional $phi : V -> K$ that is not bounded, hence not continuous.
] <ext3D-prop-discontinuous>

#proof[
  Choose linearly independent unit vectors $e_1, e_2, dots$ in $V$, which exist because $V$ is infinite-dimensional, and extend the family to a basis of $V$ by @ext3D-cor-complement. Define $phi (e_n) = n$ and $phi = 0$ on the remaining basis elements; this defines a linear map by the universal property of a basis. Then $|phi (e_n)| = n = n norm(e_n)$, so $phi$ has no bound $|phi (v)| <= C norm(v)$, and a linear functional on a normed space is continuous exactly when it is bounded. The construction uses a Hamel basis and hence the axiom of choice; the existence of such a functional is not provable in Zermelo--Fraenkel set theory alone.
] <ext3D-proof-discontinuous>

The two failures in this section are the reason a course in functional analysis starts by restricting to *bounded* operators: on a Banach space the bounded operators form a structure rich enough for the spectral theory of @ext3D-sec-survive, while the algebraic theory of all operators is too large to say anything quantitative.

== Self-similarity of infinite-dimensional spaces <ext3D-sec-self-similar>

Dimension is a complete isomorphism invariant over a fixed field in every cardinality: a basis bijection extends to an isomorphism. Direct sum corresponds to cardinal addition. Unlike addition of natural numbers, cardinal addition is not cancellative.

#theorem("An infinite-dimensional space is isomorphic to its own square")[
  Let $V$ be an infinite-dimensional $K$-vector space. Then $V tilde.equiv V plus.o V$.
] <ext3D-thm-self-square>

#proof[
  Let $B$ be a basis of $V$. Since $B$ is infinite, it is the disjoint union $B = B_1 union B_2$ of two subsets each of cardinality $|B|$; pair up the elements of $B$ and put one element of each pair in $B_1$ and the other in $B_2$, then use $|B| dot 2 = |B|$. A basis of $K^((B_1)) plus.o K^((B_2))$ is the disjoint union of bases of the summands, so $K^((B)) tilde.equiv K^((B_1)) plus.o K^((B_2))$; and each summand is isomorphic to $V$, because spaces with bases of the same cardinality are isomorphic (map one basis bijectively onto the other and extend linearly, which is possible by the universal property of a basis). Hence $V tilde.equiv V plus.o V$.
]

#corollary("Cancellation fails")[
  Let $Z$ be infinite-dimensional and let $U, W$ be vector spaces with $dim U <= dim Z$ and $dim W <= dim Z$. Then $U plus.o Z tilde.equiv W plus.o Z$. In particular $K plus.o Z tilde.equiv K^2 plus.o Z$ although $K tilde.equiv.not K^2$.
] <ext3D-cor-no-cancellation>

#proof[
  By @ext3D-thm-rank-nullity-cardinal in the form $dim (U plus.o Z) = dim U + dim Z$ and the cardinal identity $d + z = z$ for cardinals $d <= z$ with $z$ infinite, both direct sums have dimension $dim Z$; two spaces with bases of the same cardinality are isomorphic, as in the proof of @ext3D-thm-self-square. For the last sentence take $U = K$ and $W = K^2$. The construction also shows $V tilde.equiv V plus.o K$ for every infinite-dimensional $V$: adding one dimension changes nothing.
]

The tensor product also survives, because its construction never used finiteness.

#theorem("The dimension of a tensor product")[
  Let $V, W$ be $K$-vector spaces with bases $B, C$. Then $V times.o_K W$ has basis ${b times.o c : b in B, c in C}$, so $dim (V times.o_K W) = dim V dot dim W$ as cardinals.
] <ext3D-thm-tensor-dim>

#proof[
  The construction of @co3-thm-tensor-exists, a quotient of the free module on $V times W$ by the bilinear relations, does not use finiteness. Define a bilinear map $beta : V times W -> K^(((B times C)))$ on basis vectors by $beta (b, c) = (b, c)$ and extend bilinearly; by @co3-def-tensor-product it factors as $phi compose tau$ through the tensor product. Conversely define $gamma : K^(((B times C))) -> V times.o_K W$ by $gamma ((b, c)) = b times.o c$ and extend linearly. Then $phi compose gamma$ is the identity on a basis, and $gamma compose phi$ is the identity on the pure tensors, which span; so $phi$ and $gamma$ are mutually inverse isomorphisms, and the images of the pairs $(b, c)$ are a basis. For finite dimension this is @co3-thm-tensor-kmn; the point here is that the same proof works for arbitrary cardinals, giving dimensions such as
  $
    dim (RR times.o_QQ RR) \
    &= 2^(aleph_0) dot 2^(aleph_0) \
    &= 2^(aleph_0).
  $
]

== What survives and what fails <ext3D-sec-survive>

Rank--nullity (@co3-thm-rank-nullity) generalizes verbatim in cardinal arithmetic, which explains why finite-dimensional subtraction ($dim "im" T = dim V - dim "ker" T$) fails for infinite cardinals.

#theorem("Rank--nullity in cardinal form")[
  Let $V, W$ be $K$-vector spaces and $T : V -> W$ linear. Then
  $ dim V = dim "ker" T + dim "im" T, $
  where the sum is cardinal arithmetic.
] <ext3D-thm-rank-nullity-cardinal>

#proof[
  Let $C$ be a basis of $"ker" T$ and extend it to a basis $B$ of $V$ by @ext3D-cor-complement, so $B = C union S$ with $S$ disjoint from $C$. The image of $S$ under $T$ spans $"im" T$, because $T (C) = 0$ and $B$ spans $V$. It is also independent: a finite relation with distinct $s_i in S$ yields
  $
    sum_i c_i T (s_i) &= 0 \
    &=> T (sum_i c_i s_i) = 0 \
    &=> sum_i c_i s_i in "ker" T = "span"(C)
  $
  Since the distinct basis vectors of $B$ are independent, the coefficients vanish. Hence $T|_S$ is a bijection from $S$ to a basis of $"im" T$, and $dim V = |C| + |S| = dim "ker" T + dim "im" T$, using that $B$ is the disjoint union of $C$ and $S$. The proof uses choice twice, in the two basis extensions.
] <ext3D-proof-rank-nullity-cardinal>

#example("The finite formula fails, the cardinal one does not")[
  Let $V = K^((NN))$ and let $S$ be the right shift. Then $"ker" S = 0$ and $"im" S$ has basis $e_1, e_2, dots$, so the cardinal formula reads
  $
    dim "ker" S + dim "im" S \
    &= 0 + aleph_0 \
    &= aleph_0 \
    &= dim V.
  $
  But the quotient $V slash "im" S$ is one-dimensional, while $dim "ker" S = 0$. In finite dimension those two numbers agree because $dim V = dim "im" T + dim (V slash "im" T)$ lets one cancel $dim "im" T$; in infinite dimension cardinal cancellation fails, so $dim (V slash "im" T)$ and $dim "ker" T$ need not match even though the short exact sequence $0 -> "ker" T -> V -> "im" T -> 0$ still splits (by #part-ref(<ext3C-thm-splitting>, [Part IV's Extended Note on module theory]), splitting yields only the abstract decomposition $V tilde.equiv "ker" T plus.o "im" T$, not an equality between $dim (V slash "im" T)$ and $dim "ker" T$).
] <ext3D-ex-rank-nullity>

#example("The shift has no eigenvalue")[
  Let $V = K^((NN))$ and $S (e_n) = e_(n + 1)$ as above, over any field $K$. Suppose $S v = lambda v$ with $v != 0$, and let $m$ be the largest index with $c_m != 0$; the expressions are
  $
    v &= sum_(n <= m) c_n e_n \
    S v &= sum_(n <= m) c_n e_(n + 1)
  $
  The coefficient of $e_(m + 1)$ in $S v$ is $c_m != 0$, while its coefficient in $lambda v$ is zero for every $lambda$. Thus $S$ has no eigenvector, even over $CC$. Contrast @co3-thm-eigenvalue-exists, where finite dimension produced a polynomial annihilating $T$.
] <ext3D-ex-shift-no-eigenvalue>

The minimal polynomial also need not exist. For example, when $"char" K = 0$, the differentiation operator $D$ of @ext3D-ex-infinite-matrices (a) is annihilated by no nonzero polynomial of the form
  $
    p (t) = sum_(j = k)^d c_j t^j
  $
with $c_k != 0$, because $D^j (x^k) = 0$ for $j > k$ leaves $p (D)(x^k) = c_k k! != 0$, so $I, D, D^2, dots$ are linearly independent (by contrast, in characteristic $p > 0$ one has $D^p = 0$ and $D$ has minimal polynomial $t^p$). When a minimal polynomial does exist, @co3-thm-minimal-polynomial-criterion remains valid: its polynomial projections require no dimension bound. Likewise, an eigenbasis exists exactly when $V$ is the direct sum of its eigenspaces, but equality of cardinal dimensions no longer proves that the eigenspaces span.

Four formulations preserve or replace the finite-dimensional theory in infinite dimension:

+ *Bounded operators and the continuous dual.* On a normed space one can restrict to bounded linear maps and the continuous dual $V'$ of bounded functionals. A bounded functional is determined by its values on a dense set. On a Hilbert space the Riesz representation theorem identifies $V'$ isometrically with $V$ itself, conjugate-linearly over $CC$.

+ *Spectrum in place of eigenvalues.* For a bounded operator $T$ on a nonzero complex Banach space, the *spectrum* is the set of $lambda$ for which $T - lambda I$ is not invertible in the algebra of bounded operators. It is always non-empty and compact. The right shift on the standard Hilbert sequence space $ell^2 (NN)$ has spectrum the closed unit disk, although it has no eigenvectors.

+ *Spectral theory of compact and self-adjoint operators.* A compact self-adjoint operator on a Hilbert space has a finite or countably infinite set of nonzero eigenvalues, each of finite multiplicity, with no possible accumulation point except $0$. An orthonormal basis of eigenvectors is obtained by combining orthonormal bases of the nonzero eigenspaces and the kernel. The finite-dimensional case over $RR$ is @co3-thm-spectral-real.

+ *Cardinal rank--nullity.* @ext3D-thm-rank-nullity-cardinal survives verbatim, and the universal properties of quotients, kernels and cokernels survive because they are stated by diagrams rather than by dimension counts: the first isomorphism theorem of #part-ref(<co3-thm-first-iso-modules>, [the first isomorphism theorem for modules]) holds for arbitrary modules, as its proof uses only the universal property.

#remark("Hahn--Banach replaces basis extension")[
  In finite dimension a functional on a subspace extends to the whole space by extending a basis, and @ext3D-prop-annihilators (c) used exactly that. The algebraic extension is still available in infinite dimension, since every independent set extends to a basis, but it gives no control on the size of the extension. The bounded version is the Hahn--Banach theorem: a bounded functional on a subspace of a normed space extends to the whole space with the same norm. Hahn--Banach is not a theorem of Zermelo--Fraenkel set theory without choice, and it is strictly weaker than the full axiom of choice. The analytic theory replaces basis extension by this theorem and the algebraic dual by the continuous dual, which is why the strict inequality of @ext3D-thm-dual-larger disappears in analysis.
]

#remark("Why countable examples suffice")[
  Every infinite-dimensional space contains a subspace of countable dimension: take a countably infinite independent set, which exists because a basis is infinite, and its span. All the failures in this chapter already occur in that subspace, and the shift of @ext3D-ex-shift-no-eigenvalue is defined on it. This is why the counterexamples in the literature are usually countable, and it is also why the failures cannot be removed by assuming that the space is "large": they occur in the smallest infinite dimension.
]

#key-idea[
  Finite dimension supplies cancellative dimension counting and ensures that every operator has a nonzero annihilating polynomial. On a nonzero space over an algebraically closed field, such an annihilator yields an eigenvalue by factoring into linear terms. The infinite-dimensional shift is injective but not surjective, and it has no nonzero annihilating polynomial: the vectors $e_0, S e_0, S^2 e_0, dots$ are independent. The polynomial root theorem does not change, and a family of cardinality greater than the dimension is still dependent. Universal properties of kernels, quotients and tensor products also survive; cardinal rank--nullity and the spectrum take the place of particular finite-dimensional arguments.
]

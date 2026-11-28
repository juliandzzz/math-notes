#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note, solution, lean-source
#import "/notes/parts/04-algebra-representation/lib.typ": reading-guide
#import "/notes/common/diagrams.typ": dgm-img
#import "/notes/common/lean.typ": lean-snippet

= Modules and Vector Spaces <co3-unit-modules>

When scalars come from a field such as $RR$ or $QQ$, linear algebra behaves predictably: every subspace admits a complementary subspace, every finitely generated space has a basis of fixed cardinality (its dimension), and linear maps satisfy rank--nullity. What happens if we allow scalars from a general ring such as $ZZ$ instead of a field? Immediately three pillars collapse at once: in $ZZ$, the subgroup $2 ZZ$ has no complementary subgroup $C$ with $ZZ = 2 ZZ plus.o C$, and the finite cyclic group $ZZ slash 2 ZZ$ has no basis at all because $2 dot overline(1) = 0$.

A second structural obstacle appears even over a field. Fundamental operations of algebra---multiplication $R times R -> R$, scalar action $R times M -> M$, and evaluating linear functionals $(f, v) |-> f(v)$---are *bilinear*. They are linear in each argument separately, but a nonzero bilinear map is not linear on the direct product. How do we separate the general theory of modules over any ring from the division-driven theorems over a field, and how do we build a universal module that converts bilinear maps into linear ones?

#prerequisites[
  - *Formal Part IV Core:* Abelian groups, kernels, quotients, and the first isomorphism theorem from Chapter 1 (@co3-unit-groups, @co3-thm-first-iso); rings, commutative rings, fields, ideals, and polynomial rings $K[x]$ from Chapter 2 (@co3-unit-rings, @co3-def-ring, @co3-def-field, @co3-def-polynomials).
  - *Formal Part II Core (used in @co3-sec-tensor and @co3-sec-mod-categorical):* Universal properties (#part-ref(<co2-unit-yoneda>, [Part II C3])) and adjoint functors (#part-ref(<co2-unit-adjunctions>, [Part II C5])).
  - *Informal intuition (for motivation only):* Coordinate vectors in $RR^n$, matrix multiplication, and row reduction motivate bases and duals without entering Core proofs.
]

#reading-guide((
  ([Vector spaces and subspaces], [#("\u{00A7}")20.1--20.2], [1B--1C], [---]),
  ([Span, independence, bases, dimension], [#("\u{00A7}")20.3], [2A--2C], [---]),
  ([Linear maps, null spaces, ranges], [---], [3A--3B], [---]),
  ([Products and quotients], [---], [3E], [---]),
  ([Duality], [---], [3F], [---]),
  ([Tensor products], [---], [9D], [---]),
))

== Modules over a Ring, Vector Spaces over a Field <co3-sec-modules>

#recall("Abelian groups and rings (Chapters 1\u{2013}2)")[
  In Chapter 1, an abelian group $(M, +, 0)$ carries commutative addition and negation. In Chapter 2, a ring $(R, +, dot, 0, 1)$ couples an additive abelian group with an associative multiplication with unit $1$, linked by distributivity.
]

Allowing a ring $R$ to act on an abelian group $M$ via scalar multiplication---subject to the exact distributive and associative laws of $R^n$---defines an $R$-module.

#definition("Left module over a ring")[
  Let $R$ be a ring with unit $1$. A *(left) $R$-module* is an abelian group $(M, +, 0)$ with a scalar multiplication $R times M -> M$, $(r, m) |-> r m$, satisfying for all $r, s in R$ and $m, n in M$:
  $
    r (m + n) &= r m + r n, & quad (r + s) m &= r m + s m, \
    (r s) m &= r (s m), & quad 1 m &= m.
  $
  A map $f : M -> N$ between $R$-modules is *$R$-linear* if for all $r in R$ and $m, n in M$,
  $
    f (m + n) = f (m) + f (n) quad "and" quad f (r m) = r f (m).
  $
  The category of left $R$-modules and $R$-linear maps is written $op("Mod")_R$.
] <co3-def-module>

Axioms (i) and (ii) say that $m |-> r m$ is an endomorphism of the abelian group $M$ for each $r$; axioms (ii)--(iv) say that $r |-> (m |-> r m)$ is a unital ring homomorphism $R -> "End"_ZZ (M)$. The two descriptions are the same data: a module is a representation of $R$ by endomorphisms of an abelian group. Restricting the scalar ring to a field gives the familiar notion of a vector space.

#definition("Vector space")[
  Let $K$ be a field. A *$K$-vector space* is a left $K$-module, a *$K$-linear map* is a $K$-linear map of modules, and the category is written $op("Vect")_K$.
] <co3-def-vector-space>

Specializing $R$ recovers two basic algebraic objects: $ZZ$-modules are abelian groups, while $K [x]$-modules are vector spaces equipped with a single linear operator (a perspective developed for linear operators in Chapter 5, @co3-unit-operators, and #note-ref(<ext3C>, [Part IV's Extended Note on module theory])).

#proposition([$ZZ$-modules are abelian groups])[
  Every abelian group $A$ carries exactly one $ZZ$-module structure, and every $ZZ$-linear map is a group homomorphism. Hence $op("Mod")_ZZ$ and $op("Ab")$ are isomorphic categories.
] <co3-prop-z-modules>

#proof[
  The only candidate action is $n a = a + dots.c + a$ ($n$ summands) for $n >= 0$ and $n a = -((-n) a)$ for $n < 0$, and it is forced by (ii) and (iv): $n a = (1 + dots.c + 1) a = a + dots.c + a$. It satisfies the four axioms by associativity and commutativity of addition, which is the distributive law in $ZZ$. An additive map is $ZZ$-linear because $f (n a) = n f (a)$ follows by induction on $n$. The two functors --- forget the action, and equip with the forced action --- are inverse on objects and both act as the identity on maps.
]

#example("The regular module, and matrices")[
  (i) A ring $R$ is a left module over itself by multiplication in $R$. Over a field $K$ the regular module $K$ is one-dimensional, and $"Hom"_K (K, V) tilde.equiv V$ by $f |-> f (1)$.

  (ii) For $R = M_n (K)$ the column space $K^n$ is a left $R$-module by matrix multiplication, and it has no nonzero proper submodules: a nonzero column $v$ can be sent to any prescribed column by a suitable matrix. This is a module over a non-commutative ring for $n >= 2$, and the tensor product in @co3-sec-tensor is therefore stated only for commutative rings.
] <co3-ex-regular-and-matrix-modules>

#proposition([$K [x]$-modules are vector spaces with a chosen operator])[
  Let $K$ be a field and $V$ a $K$-vector space. To give $V$ the structure of a left $K [x]$-module extending its $K$-module structure is to give a $K$-linear operator $T : V -> V$; the correspondence is $x v = T (v)$.
] <co3-prop-polynomial-modules>

#proof[
  Given a $K [x]$-module structure, $T (v) = x v$ is $K$-linear by (i) and the fact that the action extends the $K$-action. Conversely, given $T$, define $p v = p (T)(v)$, where $p (T)$ is the operator obtained by evaluating $p$ at $T$. This is well defined because $K [x]$ consists of finite sums, and the axioms follow from the ring laws in $K [x]$ and the fact that polynomials in one operator commute. The constructions are inverse: from $T$ one recovers $x v = T (v)$, and from an action one recovers $p v = p (T)(v)$ by induction on the degree.
]

Two modules over $K [x]$ are isomorphic exactly when the corresponding operators are conjugate via a linear isomorphism (similarity in Chapter 5, @co3-unit-operators), because a $K [x]$-linear map is precisely a $K$-linear map intertwining the two operators.

Whether an abelian group admits a field action, and whether a submodule admits a direct-sum complement, depends on the invertibility of scalars in $R$.

#example([A $ZZ$-module that is not a vector space])[
  The additive group $ZZ$ is a $ZZ$-module by @co3-prop-z-modules, but it is not a $K$-vector space for any field $K$.
] <co3-ex-z-not-vector-space>

#proof[
  Suppose $ZZ$ were a $K$-vector space. If $"char" K = 2$ then $2 dot 1 = (1 + 1) dot 1 = 0$ by (ii), but $2 dot 1 = 2 != 0$ in $ZZ$. If $"char" K != 2$ then $1 slash 2 in K$ and $1 = 2 dot (1 slash 2 dot 1)$ would exhibit $1$ as twice an element of $ZZ$, which is false. So no field acts on $ZZ$.
]

#example("A submodule that is not a direct summand")[
  Let $R = ZZ$ and $M = ZZ$. The submodule $2 ZZ subset.eq ZZ$ has no complement: there is no submodule $C subset.eq ZZ$ with $ZZ = 2 ZZ plus.o C$.
] <co3-ex-two-z-not-summand>

#proof[
  Suppose $ZZ = 2 ZZ plus.o C$. The quotient map $pi : ZZ -> ZZ slash 2 ZZ$ vanishes on $2 ZZ$, so $pi|_C$ is an isomorphism: it is surjective because every class has a representative in $2 ZZ + C$, and injective because $C inter 2 ZZ = 0$. Hence $C$ has an element $c != 0$ with $2 c = 0$. But $ZZ$ is torsion-free, so $c = 0$, a contradiction. The same argument shows that $n ZZ$ has no complement in $ZZ$ for any $n >= 2$.
]

The corresponding result for vector spaces is @co3-thm-field-splits. Its proof extends a basis
by dividing by whichever nonzero field coefficient occurs, not by assuming that $2$ is invertible.

== Submodules, Spans, Bases, Dimension <co3-sec-bases>

Subgroups of a group and ideals of a ring find their module-theoretic counterpart in subsets closed under addition and scalar multiplication.

#definition("Submodule")[
  Let $R$ be a ring and $M$ a left $R$-module. A subset $N subset.eq M$ is a *submodule* if it contains $0$ and is closed under addition and scalar multiplication:
  $
    &0 in N and forall m, n in N, thin (m + n in N), \
    &forall r in R, forall m in N, thin (r m in N).
  $
  A submodule of a $K$-vector space is a *subspace*. The intersection of any family of submodules is again a submodule.
] <co3-def-submodule>

Because arbitrary intersections of submodules remain submodules, any subset $S subset.eq M$ lies inside a unique smallest submodule containing $S$.

#definition("The span")[
  Let $S subset.eq M$. The *span* of $S$ is the intersection of all submodules of $M$ containing $S$:
  $
    "span"_R (S) = lr(chevron.l S chevron.r) := inter.big {N subset.eq M : N "is a submodule and" S subset.eq N}.
  $
  A subset $S$ is a *spanning set* if $"span"_R (S) = M$, and $M$ is *finitely generated* if $exists S subset.eq M, thin (S "finite" and "span"_R (S) = M)$.
] <co3-def-span>

The intersection definition characterizes $"span"_R (S)$ from the outside; identifying it with finite linear combinations turns membership into an explicit, constructive test.

#lemma("The span is the set of finite linear combinations")[
  Let $S subset.eq M$. Then $"span"_R (S)$ is the set of all finite sums $sum_(i=1)^n (r_i s_i)$ with $n >= 0$, $r_i in R$ and $s_i in S$. In particular every element of the span is a combination of *finitely many* elements of $S$.
] <co3-lem-span-combinations>

#proof[
  Write $C$ for the set of finite combinations. It is a submodule: the empty sum is $0$, and the sum of two finite combinations is a finite combination after collecting terms. Scalar closure follows from
  $
    r sum_i (r_i s_i) = sum_i ((r r_i) s_i).
  $
  It contains $S$ since $s = 1 dot s$, so $"span"_R (S) subset.eq C$ by the definition of the span as the smallest submodule.

  Conversely, every submodule containing $S$ contains every finite combination of elements of $S$, by induction on the number of terms, using closure under addition and scalar multiplication. So $C$ is contained in every submodule containing $S$, hence in their intersection: $C subset.eq "span"_R (S)$.
]

The finiteness in @co3-lem-span-combinations is not a convention: an infinite sum has no meaning in a module, because a module has no notion of convergence. This is the first place where a statement about finite dimension is really a statement about finite sums, and it recurs whenever a proof sums over a basis.

#definition("Linear independence and basis")[
  Let $(v_i)_(i in I)$ be a family in an $R$-module $M$. It is *linearly independent* if every finite linear relation vanishes trivially:
  $
    forall "finite" J subset.eq I, forall (r_i)_(i in J) in R^J, \
    quad (sum_(i in J) r_i v_i = 0 ==> forall i in J, thin r_i = 0).
  $
  It is a *basis* if it is linearly independent and spans $M$ ($"span"_R {v_i : i in I} = M$).

  A vector space is *finite-dimensional* if it has a finite basis. In that case its *dimension*
  $dim_K V$ is the cardinality of a finite basis, independent of the choice by @co3-cor-bases-same-size.
] <co3-def-basis>

#example([Bases in $RR^2$ versus generating sets in $ZZ slash 6 ZZ$])[
  (a) In $RR^2$, the standard vectors $e_1 = (1, 0)$ and $e_2 = (0, 1)$ span and satisfy $a e_1 + b e_2 = 0 ==> a = b = 0$, so $(e_1, e_2)$ is a basis. Any third vector $(x, y)$ creates a nontrivial relation $x e_1 + y e_2 - 1 dot (x, y) = 0$, and dividing by a nonzero scalar solves for one vector in terms of the others.

  (b) Over $R = ZZ$, the module $M = ZZ slash 6 ZZ$ is generated by ${2, 3}$ (since $3 - 2 = 1$). Neither element can be dropped ($lr(chevron.l 2 chevron.r) = {0, 2, 4}$ and $lr(chevron.l 3 chevron.r) = {0, 3}$), yet ${2, 3}$ is *not* linearly independent: $3 dot 2 + 0 dot 3 = 0$ is a nontrivial $ZZ$-linear relation! Even the single generator ${1}$ is dependent ($6 dot 1 = 0$), so $ZZ slash 6 ZZ$ has no basis at all.
] <co3-ex-basis-vs-z6>

As @co3-ex-basis-vs-z6 highlights, turning a dependent relation into a redundant vector requires inverting a nonzero coefficient. That single division step is the engine behind the exchange lemma and all of finite-dimensional dimension theory.

#lemma("Exchange lemma")[
  Let $K$ be a field, let $v_1, dots, v_n$ span a $K$-vector space $V$, and let $0 != w in V$. Then there is an $i$ such that the family obtained from $v_1, dots, v_n$ by replacing $v_i$ with $w$ still spans $V$.
] <co3-lem-exchange>

#proof[
  Write
  $
    w = sum_(i=1)^n (a_i v_i).
  $
  Since $w != 0$, some $a_i != 0$; fix such an $i$. Then
  $
    v_i = a_i^(-1) (w - sum_(j != i) (a_j v_j)).
  $
  This lies in the span of $w$ and the $v_j$ with $j != i$. Every other $v_j$ lies there by definition, so that span contains all the $v_j$, hence contains $V$. The step $a_i^(-1)$ exists because $K$ is a field and $a_i != 0$; over a ring the argument stops here.
]

Iterating the exchange lemma trades elements of a spanning family one by one for elements of an independent family, capping the size of every independent family by the size of any spanning set.

#theorem("Steinitz exchange")[
  Let $K$ be a field and $V$ a $K$-vector space spanned by $v_1, dots, v_n$. If $w_1, dots, w_m in V$ are linearly independent, then $m <= n$.
] <co3-thm-steinitz>

#proof[
  *Proof strategy.* Build a sequence of $n$-element spanning sets $w_1, dots, w_k, u_(k+1), dots, u_n$ by induction on $k$: at each step $w_(k+1)$ cannot lie in $"span"(w_1, dots, w_k)$ without contradicting independence, so some remaining $u_j$ carries a nonzero coefficient and can be exchanged for $w_(k+1)$ via @co3-lem-exchange.

  We show by induction on $k$, for $0 <= k <= min(m, n)$, that $V$ has a spanning family of $n$ elements of the form $w_1, dots, w_k, u_(k+1), dots, u_n$, where the $u$'s are among the $v$'s. For $k = 0$ this is the hypothesis. If $k < min(m, n)$, the vector $w_(k+1)$ is a combination of the spanning family, and is not a combination of $w_1, dots, w_k$ alone, since that would express $w_(k+1)$ as a combination of the other $w$'s and contradict independence. Thus some coefficient $c_j$ of a remaining $u_j$ is nonzero, and @co3-lem-exchange replaces that $u_j$ by $w_(k+1)$ while keeping a spanning family of $n$ elements.

  If $m > n$, the induction reaches $k = n$ and gives a spanning family consisting of $w_1, dots, w_n$. Since it spans $V$, it spans $w_(n+1)$, contradicting the linear independence of $w_1, dots, w_(n+1)$. Therefore $m <= n$.
]

Applying Steinitz exchange symmetrically to two finite bases proves that basis size is an invariant of $V$.

#corollary("Any two finite bases have the same cardinality")[
  Let $K$ be a field and $V$ a finite-dimensional $K$-vector space. If $v_1, dots, v_n$ and $w_1, dots, w_m$ are both bases of $V$, then $n = m$.
] <co3-cor-bases-same-size>

#proof[
  The family $v$ spans and the family $w$ is independent, so $m <= n$ by #part-ref(<co3-thm-steinitz>, [the Steinitz exchange theorem]). Interchanging the two families gives $n <= m$.
]

This invariance lets us attach unambiguous numerical invariants to spaces and linear maps.

#definition("Dimension, rank and nullity")[
  Let $V$ be a finite-dimensional $K$-vector space. Its *dimension* $dim_K V$ is the cardinality of any basis; @co3-cor-bases-same-size shows that this is well defined. For a linear map $T : V -> W$ between finite-dimensional spaces, the *rank* is $dim_K ("im" T)$ and the *nullity* is $dim_K ("ker" T)$.
] <co3-def-dimension>

Bases exist for finitely generated spaces, and the proof is the greedy algorithm: discard elements of a finite spanning set until nothing more can be discarded.

#proposition("A finitely generated vector space has a basis")[
  Let $K$ be a field and $V$ a $K$-vector space spanned by a finite set $S$. Then $V$ has a finite basis, and every element of $V$ is a unique finite linear combination of the basis elements.
] <co3-prop-basis-exists>

#proof[
  Among the subsets of $S$ that span $V$, choose one $B$ of least cardinality; it exists because $S$ is finite. If $b in B$ were a combination of elements of $B minus {b}$, then $B minus {b}$ would span $V$, contradicting minimality, so $B$ is independent. For uniqueness, compare two expansions:
  $
    sum_i (b_i v_i) &= sum_i (c_i v_i) \
    sum_i ((b_i - c_i) v_i) &= 0.
  $
  Independence forces $b_i = c_i$.
]

Dually, any linearly independent family inside a finitely generated space can be enlarged greedily to a full basis.

#proposition("Extending an independent family to a basis")[
  Let $V$ be a finitely generated $K$-vector space and $S subset.eq V$ linearly independent. Then $S$ is finite and there is a finite basis $B$ of $V$ with $S subset.eq B$.
  Moreover, every subspace of $V$ has a finite basis.
] <co3-prop-extend-to-basis>

#proof[
  Fix a finite spanning set $T$. By #part-ref(<co3-thm-steinitz>, [the Steinitz exchange theorem]) every finite independent subset of $S$ has at most $|T|$ elements, so $S$ itself has at most $|T|$ elements and is finite. Among the independent subsets of $S union T$ containing $S$, choose one $B$ of maximal cardinality. If $B$ did not span, some $t in T$ would lie outside $"span"(B)$, and then $B union {t}$ would be independent: a relation among its elements either has zero coefficient at $t$, giving a relation in $B$, or solves for $t$ as a combination of $B$. That contradicts maximality, so $B$ spans and is a basis.

  For a subspace $U subset.eq V$, the sizes of its finite independent subsets are bounded by $|T|$
  by @co3-thm-steinitz. Choose one of largest size (the empty set is a candidate). If it did not
  span $U$, adjoining a vector of $U$ outside its span would enlarge this independent set. Thus
  it is a finite basis of $U$.
]

The two propositions above are exactly where finite generation is used, and the hypothesis is not removable without choice: Extended Note 3 shows that over an arbitrary field every vector space has a basis via Zorn's lemma. Over a ring that is not a field a finitely generated module need not have a basis at all, as $ZZ slash 6 ZZ$ (@co3-ex-basis-vs-z6) and $ZZ slash 2 ZZ$ demonstrate.

#example([Dimension of sum and intersection of planes in $RR^3$])[
  In $RR^3$, let $U = {(x, y, 0) : x, y in RR}$ and $W = {(0, y, z) : y, z in RR}$. Both $U$ and $W$ are $2$-dimensional planes, their intersection $U inter W = {(0, y, 0) : y in RR}$ is a $1$-dimensional line, and their sum $U + W = RR^3$ has dimension $3$. Observe that $dim(U + W) + dim(U inter W) = 3 + 1 = 2 + 2 = dim U + dim W$, because the shared basis vector $(0, 1, 0)$ of $U inter W$ extends to bases of $U$ and $W$ that combine without redundancy.
] <co3-ex-dim-formula-r3>

This basis-extension counting works for any pair of finite-dimensional subspaces.

#theorem("Dimension formula for subspaces")[
  Let $U, W$ be finite-dimensional subspaces of a $K$-vector space $V$. Then
  $ dim (U + W) + dim (U inter W) = dim U + dim W. $
] <co3-thm-dimension-formula>

#proof[
  *Proof strategy.* Start from a basis of $U inter W$, extend it separately to bases of $U$ and $W$ using @co3-prop-extend-to-basis, and check that the union of the three pieces is linearly independent (hence a basis of $U + W$) by pushing any relation into $U inter W$.

  By @co3-prop-extend-to-basis, $U inter W$ has a finite basis $u_1, dots, u_r$, which extends
  separately to a basis $u_1, dots, u_r, a_1, dots, a_s$ of $U$ and to a basis
  $u_1, dots, u_r, b_1, dots, b_t$ of $W$. We claim that the combined family
  $u_1, dots, u_r, a_1, dots, a_s, b_1, dots, b_t$ is a basis of $U + W$.

  It spans, since every element of $U + W$ is a sum of a combination of the $u$'s and $a$'s and a combination of the $u$'s and $b$'s. It is independent: suppose
  $
    sum_i (alpha_i u_i) + sum_j (beta_j a_j) + sum_k (gamma_k b_k) = 0.
  $
  Put $z = sum_k (gamma_k b_k)$. The relation gives
  $
    z = -(sum_i (alpha_i u_i) + sum_j (beta_j a_j)) in U.
  $
  Thus $z in U inter W$, and for some $delta_i$, $z = sum_i (delta_i u_i)$. Consequently
  $
    sum_k (gamma_k b_k) - sum_i (delta_i u_i) = 0.
  $
  The family $u_1, dots, u_r, b_1, dots, b_t$ is a basis of $W$, hence independent, so all $gamma_k$ and $delta_i$ vanish. What remains is $sum_i (alpha_i u_i) + sum_j (beta_j a_j) = 0$. Since $u_1, dots, u_r, a_1, dots, a_s$ is a basis of $U$, all $alpha_i$ and $beta_j$ vanish. Counting gives $dim (U + W) = r + s + t = (r + s) + (r + t) - r$.
]

Basis extension also yields direct-sum complements for every subspace of a finite-dimensional space.

#proposition("Every subspace of a finite-dimensional space has a complement")[
  Let $U subset.eq V$ be a subspace of a finite-dimensional $K$-vector space. Then there is a subspace $W subset.eq V$ with $V = U plus.o W$.
] <co3-prop-subspace-complement>

#proof[
  By @co3-prop-extend-to-basis, $U$ has a finite basis $u_1, dots, u_r$, and it extends to a basis
  $u_1, dots, u_r, w_1, dots, w_s$ of $V$. Let $W = "span"(w_1, dots, w_s)$. Every element of $V$ is
  a sum of an element of $U$ and an element of $W$, and $U inter W = 0$ because the full family is independent.
]

@co3-prop-subspace-complement fails for $2 ZZ subset.eq ZZ$ (@co3-ex-two-z-not-summand): both
modules are free, but a basis of $2 ZZ$ does not extend to a basis of $ZZ$.

== Linear Maps, Quotients and Duals <co3-sec-linear-maps>

Linear maps between modules play the exact role of homomorphisms for groups and rings: their kernels measure failure of injectivity, and their quotient modules satisfy a universal property.

#definition("Linear map, kernel, image")[
  Let $M, N$ be left $R$-modules. A map $T : M -> N$ is *$R$-linear* if for all $m, m' in M$ and $r in R$,
  $
    T (m + m') = T (m) + T (m') quad "and" quad T (r m) = r T (m).
  $
  Its *kernel* and *image* are the submodules
  $
    "ker" T = {m in M : T (m) = 0}, quad "im" T = {T (m) : m in M},
  $
  and $T$ is injective if and only if $"ker" T = {0}$.
] <co3-def-kernel-image>

Because the underlying addition of $M$ is abelian, every submodule $N subset.eq M$ is automatically normal as an additive subgroup. Unlike rings (@co3-def-ideal), checking that coset scaling $r (m + N) = r m + N$ is well defined requires only submodule closure under $R$, with no extra two-sided condition.

#definition("Quotient module")[
  Let $N subset.eq M$ be a submodule. The *quotient* $M slash N$ is the abelian group of cosets $m + N$ with the action $r (m + N) = r m + N$. The *quotient map* $q : M -> M slash N$ is $R$-linear and surjective with kernel $N$.
] <co3-def-module-quotient>

#example([Quotient modules: $RR^3 slash RR e_3$ and $ZZ slash 2 ZZ$])[
  (a) In $M = RR^3$, let $N = RR e_3 = {(0, 0, z) : z in RR}$. Two vectors $(x, y, z)$ and $(x', y', z')$ lie in the same coset iff $x = x'$ and $y = y'$, so projecting $(x, y, z) |-> (x, y)$ induces an isomorphism $RR^3 slash RR e_3 tilde.equiv RR^2$.

  (b) Over $R = ZZ$, taking $N = 2 ZZ subset.eq ZZ = M$ yields the quotient $ZZ$-module $ZZ slash 2 ZZ$, showing that a quotient of a free $ZZ$-module need not have a basis.
] <co3-ex-quotient-modules>

Just as in Chapters 1 and 2, the quotient map $q : M -> M slash N$ is universal among $R$-linear maps vanishing on $N$, and the first isomorphism theorem is an immediate corollary.

#theorem("Universal property of the quotient")[
  Let $N subset.eq M$ be a submodule and $f : M -> P$ be $R$-linear with $N subset.eq "ker" f$. Then there is a unique $R$-linear $overline(f) : M slash N -> P$ with $overline(f) compose q = f$.
] <co3-thm-module-quotient-universal>

#dgm-img("part3-core-unit03-modules-vector-spaces-201")

#proof[
  *Existence.* Define $overline(f)(m + N) = f (m)$. If $m + N = m' + N$ then $m - m' in N subset.eq "ker" f$, so $f (m) = f (m')$ and the map is well defined; it is $R$-linear because $f$ is and the action on cosets is defined representative-wise. Finally $overline(f)(q (m)) = f (m)$.

  *Uniqueness.* If $g$ is another such map, then $g (m + N) = g (q (m)) = f (m) = overline(f)(m + N)$, since $m + N = q (m)$.
]

Setting $N = "ker" f$ gives the module isomorphism theorem over any ring $R$.

#theorem("First isomorphism theorem for modules")[
  Let $f : M -> N$ be $R$-linear. Then
  $ M slash "ker" f tilde.equiv "im" f $
  as $R$-modules, by $m + "ker" f |-> f (m)$.
] <co3-thm-first-iso-modules>

#proof[
  Apply @co3-thm-module-quotient-universal to $f$ regarded as a map into $N$: it gives an $R$-linear map $M slash "ker" f -> N$ with image exactly $"im" f$. It is surjective onto $"im" f$ by definition, and its kernel is zero, since $f (m) = 0$ means $m in "ker" f$ and $m + "ker" f$ is the zero coset. The argument uses no hypothesis on $R$ and no finiteness; it is the module form of @co3-thm-first-iso.
]

Over a general ring the first isomorphism theorem gives $M slash "ker" f tilde.equiv "im" f$ without numerical invariants; over a field, basis cardinality converts that isomorphism into the dimension count below.

#theorem("Rank--nullity")[
  Let $K$ be a field, $V$ and $W$ be $K$-vector spaces with $V$ finite-dimensional, and $T : V -> W$ be $K$-linear. Then
  $ dim_K V = dim_K ("ker" T) + dim_K ("im" T). $
] <co3-thm-rank-nullity>

#proof[
  *Proof strategy.* Pick a basis $u_1, dots, u_k$ of $"ker" T$, extend it to a basis $u_1, dots, u_k, v_(k+1), dots, v_n$ of $V$ via @co3-prop-extend-to-basis, and prove that $T(v_(k+1)), dots, T(v_n)$ form a basis of $"im" T$.

  The subspace consequence of #part-ref(<co3-thm-steinitz>, [the Steinitz exchange theorem]) in
  @co3-prop-extend-to-basis gives a finite basis $u_1, dots, u_k$ of $"ker" T$, which extends to
  a basis $u_1, dots, u_k, v_(k+1), dots, v_n$ of $V$.

  We claim $T (v_(k+1)), dots, T (v_n)$ is a basis of $"im" T$. It spans: for
  $
    v = sum_(i <= k) (a_i u_i) + sum_(j > k) (b_j v_j)
  $
  we have
  $
    T (v) = sum_(j > k) (b_j T (v_j)),
  $
  since $T (u_i) = 0$. It is independent: if $sum_(j > k) (b_j T (v_j)) = 0$, then
  $
    sum_(j > k) (b_j v_j) in "ker" T,
  $
  so it is a combination of $u_1, dots, u_k$, and independence of the basis of $V$ forces all $b_j = 0$. Hence $dim "im" T = n - k$ and $dim V = k + (n - k)$.
]

The proof uses finite dimension to obtain a finite basis for the kernel, extend it to a basis of $V$,
and count. Over a general ring, counting elements of a free basis need not be possible. For example,
$ZZ -> ZZ slash 2 ZZ$ has kernel $2 ZZ$ and image $ZZ slash 2 ZZ$, and the image has no basis.

#example([Rank--nullity and coordinate functionals on $RR^3$])[
  Let $T : RR^3 -> RR^2$ be $T(x, y, z) = (x + z, y - z)$. The kernel is ${( -t, t, t ) : t in RR}$, spanned by $(-1, 1, 1)$, so nullity is $1$; the images $T(e_1) = (1, 0)$ and $T(e_2) = (0, 1)$ span $RR^2$, so rank is $2$, checking $1 + 2 = 3$. Meanwhile, the three coordinate maps $f_1(x, y, z) = x$, $f_2(x, y, z) = y$, $f_3(x, y, z) = z$ are linear functionals $RR^3 -> RR$ forming the dual basis to $(e_1, e_2, e_3)$.
] <co3-ex-rank-dual-r3>

Formalizing coordinate extraction as a vector space of linear maps produces the dual space.

#definition("Dual space and dual map")[
  Let $K$ be a field and $V$ a $K$-vector space. The *dual space* is $V^* = "Hom"_K (V, K)$, with the pointwise operations. For $T : V -> W$ linear the *dual* (or transpose) is $T^* : W^* -> V^*$, $T^*(g) = g compose T$; the assignment is contravariant, $(S compose T)^* = T^* compose S^*$ and $(id_V)^* = id_(V^*)$.
] <co3-def-dual>

A basis of $V$ produces a family of functionals, the coordinate functionals, and the question is whether they form a basis of the dual. They always exist and are always independent; the spanning half is where finite dimension is needed.

#theorem("The dual basis")[
  Let $K$ be a field and $v_1, dots, v_n$ a basis of the finite-dimensional space $V$. Define $f_i : V -> K$ by $f_i (v_j) = delta_(i j)$ and linear extension. Then $f_1, dots, f_n$ is a basis of $V^*$; in particular
  $ dim_K V^* = dim_K V. $
] <co3-thm-dual-basis>

#proof[
  *Well defined.* Every $v in V$ is a unique finite combination $sum_j (c_j v_j)$, by @co3-prop-basis-exists, so $f_i (v) = c_i$ defines a function, linear because coefficients of a sum add.

  *Independent.* If $sum_i (lambda_i f_i) = 0$, evaluating at $v_j$ gives $lambda_j = 0$.

  *Spanning.* Let $f in V^*$ and define $g = sum_i (f (v_i) f_i)$. Then $g (v_j) = f (v_j)$ for every $j$, and two linear maps that agree on a spanning set agree everywhere, so $g = f$. The sum is finite because there are $n$ basis elements.
]

The finiteness enters at the last sentence of the spanning argument: for an infinite basis the coordinate functionals are still well defined, because each vector is a *finite* combination, and still independent, but the sum $sum_i (f (v_i) f_i)$ over an infinite index set has no meaning in $V^*$. Extended Note 3 shows that then $V^*$ is strictly larger than $V$, so no basis of $V$ gives one of $V^*$.

== Tensor Products <co3-sec-tensor>

Over a commutative ring, multiplication in the ring, its action on a module, and evaluation against
the dual are bilinear. A nonzero bilinear map $beta$ is not linear on the direct product: if it were
additive there, then $beta(m, n) = beta(m, 0) + beta(0, n) = 0$ for all $m, n$.

#definition("Bilinear map")[
  Let $R$ be a commutative ring and $M, N, P$ be $R$-modules. A map $beta : M times N -> P$ is *$R$-bilinear* if it is $R$-linear in each variable with the other held fixed: for all $m, m' in M$, $n, n' in N$, and $r in R$,
  $
    beta(m + m', n) &= beta(m, n) + beta(m', n), & quad beta(r m, n) &= r beta(m, n), \
    beta(m, n + n') &= beta(m, n) + beta(m, n'), & quad beta(m, r n) &= r beta(m, n).
  $
] <co3-def-bilinear>

#example("Why bilinear maps are not linear on M x N")[
  Consider multiplication $mu : RR times RR -> RR$, $mu(x, y) = x y$, or the standard dot product $beta : RR^2 times RR^2 -> RR$, $beta(u, v) = u_1 v_1 + u_2 v_2$. Both are $RR$-bilinear, yet neither is linear on the product space: $mu(2 dot (1, 1)) = mu(2, 2) = 4 != 2 = 2 mu(1, 1)$. Moreover, $mu$ vanishes on $(1, 0)$ and $(0, 1)$, whereas $mu((1, 0) + (0, 1)) = mu(1, 1) = 1 != 0 + 0$.
] <co3-ex-bilinear-nonlinear>

To bring bilinear maps inside $op("Mod")_R$, we introduce a universal module $M times.o_R N$ equipped with a bilinear map $tau$ such that every bilinear map out of $M times N$ factors uniquely through a *linear* map out of $M times.o_R N$.

#definition("Tensor product")[
  Let $R$ be a commutative ring and $M, N$ be $R$-modules. A *tensor product* of $M$ and $N$ over $R$ is an $R$-module $M times.o_R N$ equipped with an $R$-bilinear map $tau : M times N -> M times.o_R N$ satisfying the universal property
  $
    forall P in op("Mod")_R, forall R"-bilinear" beta : M times N -> P, \
    quad exists! overline(beta) in "Hom"_R (M times.o_R N, P), quad overline(beta) compose tau = beta.
  $
  The element $tau (m, n)$ is written $m times.o n$.
] <co3-def-tensor-product>

Before proving that a tensor product exists, notice that its universal property already pins it down up to unique isomorphism---so any two constructions yield the same module.

#theorem("The tensor product is unique up to unique isomorphism")[
  Let $R$ be a commutative ring, $M, N$ be $R$-modules, and let $(T, tau)$, $(T', tau')$ both satisfy the universal property of @co3-def-tensor-product. Then there is a unique $R$-linear isomorphism $phi : T -> T'$ with $phi compose tau = tau'$.
] <co3-thm-tensor-unique>

#proof[
  Apply the universal property of $(T, tau)$ to $tau'$: it gives $phi : T -> T'$ with $phi compose tau = tau'$. Apply that of $(T', tau')$ to $tau$: it gives $psi : T' -> T$ with $psi compose tau' = tau$. Then $(psi compose phi) compose tau = tau$, and so does $id_T$, so $psi compose phi = id_T$ by uniqueness; symmetrically $phi compose psi = id_(T')$. Thus $phi$ is an isomorphism, and it is unique because any map $chi : T -> T'$ with $chi compose tau = tau'$ satisfies uniqueness in the universal property for $beta = tau'$.
]

Uniqueness uses the universal property twice and says nothing about what the elements of a tensor product look like. Existence is a concrete construction: take the free module of all formal $R$-linear combinations of pairs $(m, n)$ and quotient out exactly the relations needed to force bilinearity.

#theorem("Existence, for a commutative ring")[
  Let $R$ be a commutative ring and $M, N$ be $R$-modules. A tensor product $M times.o_R N$ exists.
] <co3-thm-tensor-exists>

#proof[
  *Proof strategy.* Form the free $R$-module $F$ on the set $M times N$, quotient by the submodule $D$ generated by all four bilinearity relations, and check via @co3-thm-module-quotient-universal that every bilinear map $M times N -> P$ induces a linear map $F -> P$ killing $D$, hence a unique linear map $F slash D -> P$.

  Let $F$ be the free $R$-module on the set $M times N$: its elements are formal finite sums $sum r_(m,n) e_(m,n)$, and any function $M times N -> P$ into an $R$-module extends uniquely to a linear map $F -> P$. Note that $F$ needs $R$ to carry left scalar multiplication; to make $r(m times.o n) = (r m) times.o n = m times.o (r n)$ hold simultaneously without conflict when defining $M times.o_R N$ as a left $R$-module, $R$ is assumed commutative. Let $D subset.eq F$ be the submodule generated by all elements of the forms
  $
    e_(m+m', n) - e_(m,n) - e_(m',n), quad & e_(m,n+n') - e_(m,n) - e_(m,n'), \
    e_(r m, n) - r e_(m,n), quad & e_(m, r n) - r e_(m,n),
  $
  and put $T = F slash D$ with $tau (m,n) = e_(m,n) + D$.

  Each generating relation enforces one of the four bilinearity equations, so $tau$ is bilinear. For the universal property, let $beta : M times N -> P$ be bilinear. The universal property of $F$ gives a linear $phi : F -> P$ with $phi (e_(m,n)) = beta (m,n)$, and $phi$ vanishes on the four generating families of $D$, hence on $D$, hence factors through $T$ by @co3-thm-module-quotient-universal, giving $overline(beta) : T -> P$ with $overline(beta)(m times.o n) = beta (m,n)$. It is unique because the cosets $m times.o n = e_(m, n) + D$ generate $T$: any element of $F slash D$ is a finite sum $sum r_i (e_(m_i, n_i) + D) = sum (r_i m_i) times.o n_i$.
]

In fact, the universal property alone---without peeking inside the quotient $F slash D$---implies that every element of $M times.o_R N$ is a finite sum of elementary tensors $m_i times.o n_i$.

#lemma("Elementary tensors span")[
  Every element of $M times.o_R N$ is a finite sum $sum_i (m_i times.o n_i)$ of elementary tensors, so two linear maps out of $M times.o_R N$ that agree on all elementary tensors are equal.
] <co3-lem-elementary-span>

#proof[
  Let $S subset.eq M times.o_R N$ be the set of finite sums of elementary tensors. It is a submodule: it contains $0$ and is closed under addition by concatenating sums. Scalar closure follows from
  $
    r sum_i (m_i times.o n_i) = sum_i ((r m_i) times.o n_i).
  $
  Since $S$ contains every elementary tensor, $tau$ corestricts to a bilinear map $M times N -> S$, whose induced linear map $phi : M times.o_R N -> S$ satisfies: the composite of $phi$ with the inclusion $i : S arrow.r.hook M times.o_R N$ is the identity, because $(i compose phi) compose tau = tau = id compose tau$ and such a map is unique. Hence $i$ is surjective and $S = M times.o_R N$.
]

Bilinearity gives the basic calculus of elementary tensors: $r (m times.o n) = (r m) times.o n = m times.o (r n)$, $0 times.o n = 0 = m times.o 0$, and $(m + m') times.o n = m times.o n + m' times.o n$. Yet intuition from cartesian products can mislead: an elementary tensor can collapse to zero without either factor being zero, and a general tensor need not be a single elementary tensor $u times.o v$.

#example([Collapse and rank-two tensors in $M times.o_R N$])[
  (a) Over $R = ZZ$, compute $ZZ slash 2 ZZ times.o_ZZ ZZ slash 3 ZZ$. For any $a in ZZ slash 2 ZZ$ and $b in ZZ slash 3 ZZ$, bilinearity gives
  $
    a times.o b &= (3 - 2)(a times.o b) = 3 a times.o b - 2 a times.o b \
      &= a times.o (3 b) - (2 a) times.o b = 0 - 0 = 0,
  $
  since $3 b = 0$ in $ZZ slash 3 ZZ$ and $2 a = 0$ in $ZZ slash 2 ZZ$. By @co3-lem-elementary-span, $ZZ slash 2 ZZ times.o_ZZ ZZ slash 3 ZZ = 0$!

  (b) Over $K = RR$, in $RR^2 times.o_RR RR^2$ with standard basis $e_1, e_2$, the element $e_1 times.o e_1 + e_2 times.o e_2$ is a sum of two elementary tensors and cannot be written as a single pure tensor $u times.o v = (u_1 e_1 + u_2 e_2) times.o (v_1 e_1 + v_2 e_2)$: matching coefficients via @co3-thm-tensor-kmn below would require $u_1 v_1 = 1$, $u_2 v_2 = 1$, and $u_1 v_2 = u_2 v_1 = 0$, which is impossible.
] <co3-ex-tensor-phenomena>

Two structural theorems compute tensor products explicitly: the scalar ring $R$ acts as the unit for tensoring, and over a field tensoring multiplies dimensions.

#theorem([$R times.o_R M tilde.equiv M$])[
  Let $R$ be a commutative ring and $M$ an $R$-module. Then $R times.o_R M tilde.equiv M$, by $r times.o m |-> r m$.
] <co3-thm-tensor-unit>

#proof[
  The multiplication map $mu : R times M -> M$ is bilinear, so it induces $phi : R times.o_R M -> M$ with $phi (r times.o m) = r m$. The map $psi (m) = 1 times.o m$ is linear, $phi compose psi = id_M$, and $psi(phi (r times.o m)) = 1 times.o (r m) = r times.o m$ by bilinearity. Since elementary tensors span (@co3-lem-elementary-span), $psi compose phi = id$.
]

Next we determine a basis---and hence the dimension---of a tensor product of finite-dimensional coordinate spaces.

#theorem([$K^m times.o_K K^n tilde.equiv K^(m n)$])[
  Let $K$ be a field with standard bases $e_1, dots, e_m$ of $K^m$ and $f_1, dots, f_n$ of $K^n$. Then the family $e_i times.o f_j$ is a basis of $K^m times.o_K K^n$, which is therefore $m n$-dimensional.
] <co3-thm-tensor-kmn>

#proof[
  *Spanning.* By @co3-lem-elementary-span it is enough to write every $a times.o b$ as a combination of the $e_i times.o f_j$. With $a = sum_i (a_i e_i)$ and $b = sum_j (b_j f_j)$, bilinearity gives
  $
    a times.o b = sum_(i, j) (a_i b_j (e_i times.o f_j)).
  $
  *Independent.* Let $E_(i j)$ be the matrix with entry $1$ in position $(i,j)$ and $0$ elsewhere. The map $(a, b) |-> (a_i b_j)_(i j)$ is bilinear, so it induces a linear map $phi : K^m times.o_K K^n -> M_(m times n)(K)$ with $phi (e_i times.o f_j) = E_(i j)$. The $E_(i j)$ are linearly independent. Any linear relation among the $e_i times.o f_j$ maps under $phi$ to a relation among the $E_(i j)$, so all its coefficients vanish. Thus the $e_i times.o f_j$ are independent, and they number $m n$.
]

#recall("Adjoint functors (Part II C5)")[
  In Part II, #part-ref(<co2-def-adjunction>, [Chapter 5]) defines an adjunction $F tack.l U$ as a natural bijection $"Hom"(F(M), P) tilde.equiv "Hom"(M, U(P))$ in both arguments.
]

For modules over a commutative ring, fixing $N$ pairs the tensor functor $(-) times.o_R N$ with the linear-map functor $"Hom"_R (N, -)$ in exact analogy with currying functions in Part I.

#theorem("Tensor--hom adjunction")[
  Let $R$ be a commutative ring and $M, N, P$ be $R$-modules. There is an isomorphism of $R$-modules
  $ "Hom"_R (M times.o_R N, P) tilde.equiv "Hom"_R (M, "Hom"_R (N, P)), $
  natural in $M$, $N$ and $P$.
] <co3-thm-tensor-hom>

#proof[
  *Proof strategy.* Match both sides with the $R$-module of $R$-bilinear maps $M times N -> P$---the left side via the universal property of $M times.o_R N$ and the right side by currying $m |-> (n |-> beta(m, n))$---and verify naturality directly on elementary tensors.

  *Isomorphism.* Both $"Hom"_R (M times.o_R N, P)$ and $"Hom"_R (M, "Hom"_R (N, P))$ carry pointwise $R$-module structures because $R$ is commutative (so $r phi$ is again $R$-linear: $(r phi)(s x) = r(s phi(x)) = s((r phi)(x))$). Given $F : M times.o_R N -> P$, define $Phi(F) : M -> "Hom"_R (N, P)$ by $Phi(F)(m)(n) = F(m times.o n)$. By bilinearity of $tau$, $Phi(F)(m)$ is $R$-linear in $n$ and $m |-> Phi(F)(m)$ is $R$-linear in $m$. Conversely, given $g : M -> "Hom"_R (N, P)$, the map $(m, n) |-> g(m)(n)$ is $R$-bilinear, so @co3-def-tensor-product gives a unique $R$-linear $Psi(g) : M times.o_R N -> P$ with $Psi(g)(m times.o n) = g(m)(n)$. Clearly $Phi(Psi(g)) = g$, and $Psi(Phi(F))(m times.o n) = F(m times.o n)$ forces $Psi(Phi(F)) = F$ by @co3-lem-elementary-span. Both $Phi$ and $Psi$ are $R$-linear.

  *Naturality.* Let $u : M' -> M$, $v : N' -> N$, and $w : P -> P'$ be $R$-linear. On elementary tensors $m' times.o n'$, the functor $(-) times.o_R (-)$ acts as $(u times.o v)(m' times.o n') = u(m') times.o v(n')$ (induced by the bilinear map $(m', n') |-> u(m') times.o v(n')$). Precomposing $F : M times.o_R N -> P$ with $u times.o v$ and postcomposing with $w$ gives $(w compose F compose (u times.o v))(m' times.o n') = w(F(u(m') times.o v(n')))$, which under $Phi$ corresponds to $m' |-> (n' |-> w(Phi(F)(u(m'))(v(n'))))$; this is precisely $m' |-> w compose (Phi(F)(u(m'))) compose v$, establishing naturality in $M$, $N$, and $P$.
]

== The Categorical Picture <co3-sec-mod-categorical>

For any ring $R$, $op("Mod")_R$ has a zero object, kernels, cokernels, and finite direct sums. The
splitting properties of @co3-sec-bases hold over fields but can fail over a general ring.

#theorem([$op("Vect")_K$ and $op("Mod")_K$ are the same category])[
  Let $K$ be a field. The identity on objects and on morphisms is an isomorphism of categories $op("Vect")_K -> op("Mod")_K$.
] <co3-thm-vect-mod-iso>

#proof[
  By #part-ref(<co3-def-vector-space>, [the definition of a vector space]) a $K$-vector space *is* a left $K$-module and a $K$-linear map *is* a $K$-linear map of modules, so the two categories have the same objects and the same morphisms and the identity functor is its own inverse.
]

The consequence is that the forgetful functor from vector spaces to modules over the same field is an isomorphism, not merely an equivalence, so every theorem about modules specializes with no translation. Compare $op("Grp")$ and $op("Mon")$: a group is a monoid with an extra property, and the forgetful functor is full and faithful (every monoid homomorphism between groups preserves inverses), but not essentially surjective.

To phrase splitting cleanly in $op("Mod")_R$, we introduce the notion of a short exact sequence---a compact way to say that $V$ sits as an extension of $W$ by $U$.

#definition("Short exact sequence and splitting")[
  A pair of $R$-linear maps $0 -> U ->^i V ->^p W -> 0$ is a *short exact sequence* if
  $
    "ker" i = {0}, quad "im" i = "ker" p, quad "im" p = W,
  $
  that is, $i$ is injective, exactness holds at $V$, and $p$ is surjective. It *splits* if
  $
    exists s in "Hom"_R (W, V), quad p compose s = id_W
  $
  (such an $s$ is a *section* of $p$; equivalently, $V = "im" i plus.o "im" s tilde.equiv U plus.o W$).
] <co3-def-short-exact>

Over a field $K$, every finitely generated module behaves identically to $K^n$: bases exist, every subspace has a complement, and every short exact sequence splits.

#theorem("Over a field, modules are free, submodules split, and sequences split")[
  Let $K$ be a field and $M$ a finitely generated $K$-module (and let $V$ in (iii) be finitely generated). Then (i) $M$ has a finite basis, so $M tilde.equiv K^n$ is free; (ii) every subspace $U subset.eq M$ has a complement $W$, so $M = U plus.o W$; (iii) every short exact sequence $0 -> U ->^i V ->^p W -> 0$ of finitely generated $K$-vector spaces splits, with a linear $s : W -> V$ such that $p compose s = id_W$.
] <co3-thm-field-splits>

#proof[
  (i) This is @co3-prop-basis-exists.

  (ii) This is @co3-prop-subspace-complement (using @co3-prop-extend-to-basis).

  (iii) By (ii), $V = "im" i plus.o C$ for some subspace $C subset.eq V$. The restriction $p|_C : C -> W$ is injective because $"ker" p inter C = "im" i inter C = 0$, and surjective because for $w in W$ and $v in V$ with $p (v) = w$, writing $v = i (u) + c$ ($u in U$, $c in C$) gives $p (v) = p (i(u)) + p(c) = p (c)$. So $p|_C$ is an isomorphism and $s = (p|_C)^(-1)$ satisfies $p compose s = id_W$.
]

#remark("Infinite-dimensional spaces and Zorn's lemma")[
  Assuming Zorn's lemma (developed in Part I's Extended Notes and applied to vector spaces in Extended Note 3), @co3-thm-field-splits extends verbatim to *arbitrary* $K$-vector spaces without finite generation: every vector space has a basis, every subspace has a complement, and every short exact sequence of $K$-vector spaces splits.
]

The same three statements fail over $ZZ$, and each failure isolates a different use of invertible scalars.

#example([Over $ZZ$ all three statements fail])[
  (i) $ZZ slash 2 ZZ$ has no basis: a free $ZZ$-module is torsion-free, since the relation against a basis
  $ sum_i (n_i e_i) = 0 $
  forces every $n_i = 0$, but $2 dot overline(1) = 0$ with $overline(1) != 0$.

  (ii) $2 ZZ subset.eq ZZ$ has no complement, by @co3-ex-two-z-not-summand.

  (iii) The sequence $0 -> ZZ ->^(* 2) ZZ -> ZZ slash 2 ZZ -> 0$ does not split: a section $s$ would give $c = s (overline(1)) != 0$ with $2 c = 0$, impossible in $ZZ$.
] <co3-ex-z-failures>

Returning to the two questions from the opening: separating the general module constructions (submodules, quotients, first isomorphism theorem, and tensor products over commutative rings) from division-dependent theorems (Steinitz exchange, bases, dimension, rank--nullity, dual bases, splitting) explains exactly what survives over $ZZ$ and what requires a field. Meanwhile, the tensor product $M times.o_R N$ converts arbitrary $R$-bilinear maps into $R$-linear morphisms in $op("Mod")_R$ via the tensor--hom adjunction. Chapters 4 and 5 build directly on this foundation: viewing a field extension $L slash K$ as a $K$-vector space turns field degrees into dimensions, while viewing an operator $T : V -> V$ as a $K[x]$-module structure classifies operators up to similarity.

#key-idea[
  Over a field, division by a nonzero coefficient lets us trim a spanning family to a basis and
  extend an independent family to a basis. Extending the basis of a subspace yields a complement,
  which in turn splits the corresponding short exact sequence. Over $ZZ$, the argument can
  require division by a nonunit, and all three conclusions of @co3-thm-field-splits can fail.
  Over any commutative ring $R$, the tensor product $M times.o_R N$ turns bilinear maps into
  $R$-linear maps. For fixed $N$, the functor $(-) times.o_R N$ is left adjoint to $"Hom"_R (N, -)$.
]

#reference-note[
  Vector space axioms, bases, dimension, linear maps, quotients, dual spaces, and finite-dimensional tensor products follow Axler, *Linear Algebra Done Right* (4th ed.), #("\u{00A7}")#("\u{00A7}")1B--1C, #("\u{00A7}")#("\u{00A7}")2A--2C, #("\u{00A7}")#("\u{00A7}")3A--3B, #("\u{00A7}")3E, #("\u{00A7}")3F, and #("\u{00A7}")9D, with vector-space definitions also in Judson, #("\u{00A7}")#("\u{00A7}")20.1--20.3. General $R$-modules and tensor products over a commutative ring are self-contained here; for further reading see Keith Conrad's notes *Introductory Notes on Modules* and *Tensor Products*, and Part IV's Extended Notes 2 and 3 (which treat infinite-dimensional spaces via Zorn's lemma and projective/flat modules).
]

== In Lean <co3-sec-modules-lean>

Four regions of `lean/AlgebraAndRepresentation/ModulesAndVectorSpaces.lean` restate mathlib's module, basis, dual, and tensor declarations under the names used above.

#block(breakable: false)[
  #lean-source("/lean/AlgebraAndRepresentation/ModulesAndVectorSpaces.lean", "co3-modules")
  #lean-snippet("/lean/AlgebraAndRepresentation/ModulesAndVectorSpaces.lean", "co3-modules")
]

`span_le_iff` is @co3-def-span read as an order statement: the span is the least submodule containing a set. `ker_mkQ` is one half of the exactness of the quotient sequence, and `quotKerEquivRange` is #part-ref(<co3-thm-first-iso-modules>, [the first isomorphism theorem for modules]). None of the three asks $R$ to be a field, which is the formal counterpart of the remark after #part-ref(<co3-thm-first-iso-modules>, [the first isomorphism theorem for modules]): this part of the theory is available over an arbitrary ring.

#block(breakable: false)[
  #lean-source("/lean/AlgebraAndRepresentation/ModulesAndVectorSpaces.lean", "co3-bases")
  #lean-snippet("/lean/AlgebraAndRepresentation/ModulesAndVectorSpaces.lean", "co3-bases")
]

`finBasis` is @co3-prop-basis-exists in finite dimension, and its type carries the hypothesis `FiniteDimensional K V`. `finrank_eq_card_basis` is @co3-cor-bases-same-size. The displayed `finrank_range_add_finrank_ker` gives the natural-number equality in @co3-thm-rank-nullity but assumes that the codomain is finite-dimensional as well as the domain. The cardinal form for infinite dimension in @ext3D is a different declaration.

#block(breakable: false)[
  #lean-source("/lean/AlgebraAndRepresentation/ModulesAndVectorSpaces.lean", "co3-dual")
  #lean-snippet("/lean/AlgebraAndRepresentation/ModulesAndVectorSpaces.lean", "co3-dual")
]

`dualBasis` is @co3-thm-dual-basis. The index instances `[Fintype iota]` and `[DecidableEq iota]` give a finite indexing type with decidable equality; the spanning argument uses finiteness. `finrank_dual_eq` is the corollary $dim V^* = dim V$. `dualMap` is the transpose of @co3-def-dual; that its matrix in dual bases is the transpose matrix is proved in @co3-unit-operators, not here.

#block(breakable: false)[
  #lean-source("/lean/AlgebraAndRepresentation/ModulesAndVectorSpaces.lean", "co3-tensor")
  #lean-snippet("/lean/AlgebraAndRepresentation/ModulesAndVectorSpaces.lean", "co3-tensor")
]

`tmul` is the universal bilinear map of @co3-def-tensor-product; `liftEquiv` is the universal property as a linear equivalence; `lid` is @co3-thm-tensor-unit. The construction of @co3-thm-tensor-exists is not repeated in the file: mathlib builds `TensorProduct` as a quotient of a free module by the bilinear relations, exactly as in the proof.

== Exercises

#exercise([$ZZ$-module structures are forced (foundational)])[
  (a) Show from the module axioms that $(1 + 1) a = a + a$, and deduce that the $ZZ$-action on an abelian group is unique. (b) Verify the four axioms for the action of @co3-prop-z-modules, naming the law of $ZZ$ each uses. (c) Show that an additive map is $ZZ$-linear, so that $op("Mod")_ZZ$ and $op("Ab")$ have the same morphisms.
] <co3-exer-mod-zaction>

#exercise([$K [x]$-modules and operators])[
  (a) Prove both directions of @co3-prop-polynomial-modules, including the induction for $p v = p (T)(v)$. (b) For $V = K^2$ and $T$ with matrix $mat(0, 1; 0, 0)$, compute the $K [x]$-module structure and its annihilator, the ideal of $p$ with $p (T) = 0$. (c) Show that two operators give isomorphic $K [x]$-modules exactly when they are similar.
] <co3-exer-mod-polynomial>

#exercise([Rank and nullity, and their failure over $ZZ$ #("\u{25C6}")])[
  (a) Compute rank and nullity for $T : RR^3 -> RR^3$, $T (x, y, z) = (x + y, y + z, x - z)$, and check @co3-thm-rank-nullity. (b) Exhibit a basis of its kernel. (c) For $ZZ -> ZZ slash 2 ZZ$ compute kernel and image and say which step of the proof of @co3-thm-rank-nullity has no analogue.
] <co3-exer-mod-rank-nullity>

#exercise([Tensor products over $ZZ$])[
  (a) Show that $ZZ slash 2 ZZ times.o_ZZ ZZ slash 3 ZZ = 0$, by proving that every elementary tensor is $6$ times itself. (b) Show that $ZZ slash 2 ZZ times.o_ZZ ZZ slash 2 ZZ tilde.equiv ZZ slash 2 ZZ$. (c) Deduce that $M times N -> M times.o_R N$ need not be injective.
] <co3-exer-mod-tensor-z>

#exercise("Tensoring with a quotient \u{25C6}")[
  Let $R$ be a commutative ring, $I subset.eq R$ an ideal and $M$ an $R$-module. (a) Show that $(R slash I) times.o_R M tilde.equiv M slash (I M)$, where $I M$ is generated by the elements $a m$ with $a in I$, $m in M$. (b) Deduce $ZZ slash 2 ZZ times.o_ZZ ZZ slash 2 ZZ tilde.equiv ZZ slash 2 ZZ$. (c) Say which step uses the universal property of the tensor product and which the universal property of the quotient.
] <co3-exer-mod-tensor-quotient>

#exercise("The exchange argument in low dimension \u{25C6}")[
  (a) Let $v_1, v_2, v_3$ span a $K$-vector space $V$. Show that either some two of them span $V$, or the three are a basis of $V$. (b) Show that any three vectors in $K^2$ are dependent, using #part-ref(<co3-thm-steinitz>, [the Steinitz exchange theorem]) and no coordinates. (c) Give a ring $R$ and a finitely generated $R$-module with a generating set from which no element can be removed, and say which step of the exchange argument fails.
] <co3-exer-mod-exchange>

#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note, solution
#import "/notes/parts/04-algebra-representation/lib.typ": reading-guide
#import "/notes/common/diagrams.typ": dgm-img

= Module Theory and Structure Theorems <ext3C>

Over a field every module is free, every submodule is a direct summand, and every short exact sequence splits (Chapter 3); over $ZZ$ all three fail together. Separating those failures isolates two dual obstructions --- failing to be *projective* or failing to be *injective* --- characterized by one-sided inverses in the splitting lemma.

Over a principal ideal domain, Smith normal form decomposes every finitely generated module uniquely into free and cyclic torsion summands, yielding both the classification of finite abelian groups ($R = ZZ$) and Jordan canonical form ($R = K [x]$). The existence and pivot-reduction proof for Smith normal form is given below; the structure theorem and its corollaries follow from that result.

== Free modules and their universal property <ext3C-sec-free>

Throughout this chapter $R$ is a commutative ring with $1 != 0$ and modules are left $R$-modules, except where a statement explicitly allows a non-commutative ring.

#recall("Free module on a set and its universal property")[
  By #part-ref(<co3-prop-syn-free-module>, [Part V Core Chapter 2's proposition on the free $R$-module on a set]), for any ring $R$ (not necessarily commutative) and any set $S$, the *free $R$-module on $S$*, written here as $R^((S))$, is the module of finitely supported functions $f : S -> R$ under pointwise operations; with $delta_s$ equal to $1$ at $s$ and $0$ elsewhere ($delta : S -> R^((S))$, $s |-> delta_s$), every $f in R^((S))$ expands uniquely as $f = sum_(s in S) f (s) delta_s$. For every $R$-module $M$ and function $phi : S -> M$, there is a unique $R$-linear map $F : R^((S)) -> M$ with $F (delta_s) = phi (s)$ for all $s in S$, namely $F (f) = sum_(s in S) f (s) phi (s)$.
] <ext3C-thm-free-universal>

#dgm-img("part3-extended-extC-modules-31")

Read as an adjunction, this universal property says that restriction along $delta : S -> R^((S))$ is a bijection
$ op("Hom")_R (R^((S)), M) tilde.equiv op("Hom")_"Set" (S, U M), $
natural in $S$ and $M$, where $U$ forgets the module structure. That is, the free functor is left adjoint to the forgetful functor. The universal property determines $R^((S))$ up to a unique isomorphism: this is the standard argument of Part II, Chapter 4, applied to the diagram above.

#example("Free and non-free modules")[
  (a) $R^n = R^(({1, dots, n}))$ is free, with basis $delta_1, dots, delta_n$. A module is free exactly when it has a basis in the sense of @co3-def-basis, and over a field every module has one by @co3-thm-field-splits.

  (b) $ZZ slash 2 ZZ$ is not free. A free module over a domain is torsion-free: if $r x = 0$ with $r != 0$ and $x$ is a finite sum as follows:
  $
    x = sum_i x_i delta_i
  $
  then $r x_i = 0$ for every $i$, so every $x_i = 0$ and $x = 0$. Since $2 dot overline(1) = 0$ in $ZZ slash 2 ZZ$, it cannot be free. The same argument excludes every nonzero finite abelian group.

  (c) $QQ$ is not free over $ZZ$, although it is torsion-free. If $QQ$ had a basis $B$, take $b in B$ and use divisibility to find $z$ with $2 z = b$. Writing $z$ as a finite sum $sum_i z_i b_i$ over basis elements and comparing coefficients gives $2 z_i = 1$ for the coefficient of $b$, which has no solution in $ZZ$. So $QQ$ is torsion-free and still not free: torsion-freeness is necessary, not sufficient.

  (d) A submodule of a free module need not be free. In $ZZ [x]$ the ideal $(2, x)$ is not free: a nonzero ideal of a domain that is free has rank one (localize at the fraction field and use #part-ref(<ext3C-thm-rank>, [Part IV's Extended Note on module theory])), hence is principal, and $(2, x)$ is not principal, because a generator would divide both $2$ and $x$ and so be a unit.
] <ext3C-ex-free>

The example shows where the analogy with vector spaces stops. Over a field the span of any set is free on a subset of it, because coefficients can be divided; the division is exactly what parts (b) and (c) show is unavailable.

== Rank of a free module <ext3C-sec-rank>

For a vector space the cardinality of a basis is intrinsic, and Chapter 3 proves this with the Steinitz exchange argument. For free modules the corresponding statement is a theorem about the ring, not a formal consequence of the definitions.

#theorem("Rank is well defined")[
  Let $R$ be a commutative ring with $1 != 0$ and let $I$ and $J$ be sets. If
  $R^((I)) tilde.equiv R^((J))$ as $R$-modules, then $|I| = |J|$.
] <ext3C-thm-rank>

#proof[
  Choose a maximal ideal $m$ by Zorn's lemma, and let $k = R slash m$, a field.
  For any set $I$, reducing each coordinate modulo $m$ gives a surjective map
  $R^((I)) -> k^((I))$ with kernel $m R^((I))$: the coordinates have finite support,
  and a vector in the kernel is a finite sum of standard basis vectors with
  coefficients in $m$. An $R$-module isomorphism $R^((I)) -> R^((J))$ carries
  $m R^((I))$ onto $m R^((J))$ by linearity, so it induces a $k$-linear isomorphism
  $k^((I)) tilde.equiv k^((J))$. These spaces have standard bases indexed by $I$ and
  $J$; by @ext3D-thm-dimension their cardinalities agree. For finite $I$ and $J$, the
  dimension equality is the one proved by #part-ref(<co3-thm-steinitz>, [the Steinitz exchange theorem]).
  The proof uses commutativity in forming the residue field $k$.
] <ext3C-proof-rank>

#definition("Rank")[
  Let $M$ be a free module over a commutative ring $R$ with $1 != 0$. By #part-ref(<ext3C-thm-rank>, [Part IV's Extended Note on module theory]) the cardinality of a basis of $M$ is independent of the basis; it is the *rank* of $M$, written $"rank"_R M$. For a finitely generated free module this is also the least number of generators.
] <ext3C-def-rank>

#remark("Commutativity is not decoration")[
  The hypothesis that $R$ is commutative is used to turn $R slash m$ into a field. Over a non-commutative ring there may be bases of different cardinalities: if $V$ is an infinite-dimensional vector space over a field and $R = op("End")(V)$, then $R tilde.equiv R^2$ as left $R$-modules. A ring in which $R^m tilde.equiv R^n$ forces $m = n$ is said to have the *invariant basis number* property; commutative rings, and more generally all left Noetherian rings, have it. This chapter needs only the commutative case.
] <ext3C-rem-ibn>

Non-free modules such as $ZZ slash 2 ZZ$ have no basis, but they still have a minimal
number of generators ($1$ in this case). Over a domain one can also define rank
without a basis, by tensoring with the fraction field as below.

== Short exact sequences and the splitting lemma <ext3C-sec-ses>

Chapter 3 split short exact sequences of vector spaces by extending bases; over a general ring, where bases need not exist, splitting is characterized instead by one-sided inverses.

In the abelian category $R$-Mod, projective and injective modules are instances of
the abstract objects defined in
#part-ref(<co4-u3-def-projective>, [Part V Core Chapter 5: Homological Algebra and Exactness]),
expressed here through module-level lifting and extension properties.

#recall("Exact sequences, sections, and retractions")[
  By @co3-def-short-exact (and #part-ref(<co4-u3-def-exact>, [Part V Core Chapter 5's definition of exactness])), a sequence $dots -> A ->^f B ->^g C -> dots$ of $R$-modules is *exact at $B$* if $"im" f = "ker" g$, and $0 -> A ->^i B ->^q C -> 0$ is a *short exact sequence* when $i$ is injective, $q$ is surjective, and $"im" i = "ker" q$. A *section* of $q$ is a linear map $s : C -> B$ with $q compose s = id_C$, and a *retraction* of $i$ is a linear map $r : B -> A$ with $r compose i = id_A$.
]

#dgm-img("part3-extended-extC-modules-86")

#recall("Splitting lemma")[
  Because $op("Mod")_R$ is an abelian category, #part-ref(<co4-u3-prop-splitting>, [Part V Core Chapter 5's splitting proposition]) shows that for any short exact sequence $0 -> A ->^i B ->^q C -> 0$ of $R$-modules, the following are equivalent: (i) $B = i (A) plus.o C'$ for some submodule $C' subset.eq B$ (matching the biproduct decomposition $B tilde.equiv A plus.o C$ via $C' = "im" s$); (ii) $q$ has a section; and (iii) $i$ has a retraction.
] <ext3C-thm-splitting>

#recall("Over a field every short exact sequence splits")[
  In finite dimension, @co3-thm-field-splits shows that every subspace has a complement and every short exact sequence splits. Over an arbitrary $K$-vector space $0 -> U ->^i V ->^q W -> 0$, $W$ still has a basis by Zorn's lemma (@ext3D-thm-basis-exists); choosing $v in V$ with $q (v) = w$ for each basis vector $w$ defines a section $s : W -> V$, so the sequence splits by @ext3C-thm-splitting and every subspace has a complement (@ext3D-cor-complement).
] <ext3C-cor-field-splits>

#recall([Non-splitting of the short exact sequence over $ZZ$])[
  By @co3-ex-z-failures, the short exact sequence $0 -> ZZ ->^(* 2) ZZ -> ZZ slash 2 ZZ -> 0$ does not split (a section $s$ would give $c = s (overline(1)) != 0$ with $2 c = 0$ in $ZZ$), so $2 ZZ$ has no complement in $ZZ$ (see also @co3-ex-two-z-not-summand and @ext3C-thm-splitting).
] <ext3C-cor-z-splits>

This failure is not about $ZZ slash 2 ZZ$ being small: the same argument shows that $0 -> ZZ ->^(* n) ZZ -> ZZ slash n ZZ -> 0$ fails to split for every $n >= 2$. It is about $2$ having no inverse. Over a field every nonzero scalar has one, which is why the field corollary holds for every sequence at once.

== Projective and injective modules <ext3C-sec-projective>

Whether a given short exact sequence splits can be tested one module at a time. The two tests are dual to each other, and they name the two ways a module can obstruct splitting.

#recall("Projective modules")[
  Specializing #part-ref(<co4-u3-def-projective>, [Part V Core Chapter 5's definition of projective objects]) to the abelian category $op("Mod")_R$ (where epimorphisms are surjective $R$-linear maps), an $R$-module $P$ is *projective* if for every surjection $f : M -> N$ and every linear map $g : P -> N$ there exists a linear map $h : P -> M$ with $f compose h = g$.
]

#dgm-img("part3-extended-extC-modules-143")

#theorem("Characterizations of projectivity")[
  For an $R$-module $P$ the following are equivalent:

  (i) $P$ is projective;

  (ii) every short exact sequence $0 -> A -> B ->^q P -> 0$ splits;

  (iii) $P$ is a direct summand of a free module.
] <ext3C-thm-projective>

#proof[
  *(i) implies (ii).* Apply the lifting property to $q : B -> P$ and $id_P$. The resulting $h : P -> B$ satisfies $q compose h = id_P$, so $q$ has a section and #part-ref(<ext3C-thm-splitting>, [Part IV's Extended Note on module theory]) applies.

  *(ii) implies (iii).* Let $S$ be a generating set of $P$ and $q : R^((S)) -> P$ the induced surjection, which exists by #part-ref(<ext3C-thm-free-universal>, [Part IV's Extended Note on module theory]). By (ii) the sequence $0 -> "ker" q -> R^((S)) -> P -> 0$ splits, so $R^((S)) tilde.equiv "ker" q plus.o P$ and $P$ is a summand of a free module.

  *(iii) implies (i).* This is the implication (iii) $=>$ (i) of #part-ref(<co4-u3-prop-projective-free>, [Part V Core, projective modules are summands of free modules]), where the lifting argument is given in full; it is not repeated here.
]

#corollary("What is projective, and what is not")[
  (a) Every free module is projective, and every module over a field is projective.

  (b) $ZZ slash 2 ZZ$ is not projective. If it were, the sequence $0 -> ZZ ->^(* 2) ZZ -> ZZ slash 2 ZZ -> 0$ would split, contradicting #part-ref(<ext3C-cor-z-splits>, [Part IV's Extended Note on module theory]).

  (c) Over a principal ideal domain a finitely generated projective module is free.
] <ext3C-cor-projective-examples>

Part (c) uses the fact that over a principal ideal domain every submodule of a finitely generated free module is free, proved by induction on the number of free generators using that ideals are principal.

#recall("Injective modules")[
  Specializing the dual clause of #part-ref(<co4-u3-def-projective>, [Part V Core Chapter 5's definition of injective objects]) to $op("Mod")_R$ (where monomorphisms are injective $R$-linear maps by #part-ref(<co3-prop-syn-mono>, [Part V Core Chapter 2])), an $R$-module $I$ is *injective* if for every injection $f : A -> B$ and every linear map $g : A -> I$ there exists a linear map $h : B -> I$ with $h compose f = g$.
]

#theorem("Characterizations of injectivity")[
  For an $R$-module $I$ the following are equivalent:

  (i) $I$ is injective;

  (ii) every short exact sequence $0 -> I -> B -> C -> 0$ splits;

  (iii) $I$ is a direct summand of every module that contains it.
] <ext3C-thm-injective>

#proof[
  *(i) implies (ii).* As in #part-ref(<ext3C-thm-projective>, [Part IV's Extended Note on module theory]) with the arrow reversed, applying the extension property of $I$ to $I -> B$ and $id_I$ produces a retraction $B -> I$, so the sequence splits by #part-ref(<ext3C-thm-splitting>, [Part IV's Extended Note on module theory]).

  *(ii) implies (iii).* If $I subset.eq B$, then the short exact sequence $0 -> I -> B -> B slash I -> 0$ splits by (ii), so $I$ is a direct summand of $B$ by #part-ref(<ext3C-thm-splitting>, [Part IV's Extended Note on module theory]).

  *(iii) implies (i).* Let $f : A -> B$ be injective and $g : A -> I$ be $R$-linear. Form the pushout $P = (B plus.o I) slash N$, where $N = {(f (a), -g (a)) : a in A}$ is the image of $(f, -g)$, with canonical maps $iota_B (b) = (b, 0) + N$ and $iota_I (x) = (0, x) + N$. Because $(f (a), -g (a)) in N$, one has $iota_B compose f = iota_I compose g$. The map $iota_I$ is injective: if $(0, x) = (f (a), -g (a))$, then $f (a) = 0$ forces $a = 0$ since $f$ is injective, so $x = -g (0) = 0$. Identifying $I$ with $iota_I (I) subset.eq P$, hypothesis (iii) makes $iota_I (I)$ a direct summand of $P$, giving a retraction $r : P -> I$ with $r compose iota_I = id_I$. Then $h = r compose iota_B : B -> I$ satisfies
  $
    h compose f \
    &= r compose iota_B compose f \
    &= r compose iota_I compose g \
    &= g.
  $
  So $I$ is injective.
]

#recall([Injective and non-injective $ZZ$-modules])[
  By #part-ref(<co4-u3-thm-baer-enough-injectives>, [Baer's criterion in Part V Core Chapter 5]), an $R$-module is injective iff maps from left ideals of $R$ extend to $R$; over $ZZ$ every ideal is principal ($n ZZ$), so injectivity reduces to divisibility. As noted in #part-ref(<co4-u3-ex-proj-inj-z>, [Part V Core Chapter 5's module examples]), $QQ$ is injective as a $ZZ$-module whereas $ZZ$ is not (the map $2 ZZ -> ZZ$, $2 k |-> k$, or equivalently multiplication $ZZ ->^(* 2) ZZ$, admits no extension/retraction because $2 d = 1$ has no integer solution).
]

#example("Divisibility, non-freeness, and the field contrast")[
  (a) Explicitly, a $ZZ$-linear map $g : n ZZ -> QQ$ extends to $ZZ$ via $1 |-> q$ where $g (n) = n q$ ($n != 0$), so $QQ$ is injective by Baer's criterion; since $QQ$ is not free, injective does not imply free.

  (b) $ZZ$ is not a direct summand of $QQ$: a retraction $r : QQ -> ZZ$ of the inclusion
  would give $1 = r (1) = 2 r (1 slash 2)$, impossible in $ZZ$.

  (c) Over a field every module is both projective and injective, by #part-ref(<ext3C-cor-field-splits>, [Part IV's Extended Note on module theory]) and @ext3C-thm-injective (ii). So over a field the two obstructions vanish simultaneously, and over $ZZ$ both are visible.
]

#block(width: 100%, above: 0.9em, below: 1.1em)[
  #set text(size: 9pt)
  #table(
    columns: (2.1fr, 1.5fr, 1.5fr),
    inset: 4.5pt,
    align: left,
    table.header([*Property*], [*Over a field $K$*], [*Over $ZZ$*]),
    [Every module is free, @co3-thm-field-splits], [yes, using choice], [no: $ZZ slash 2 ZZ$],
    [Every submodule is a direct summand, @co3-prop-subspace-complement], [yes], [no: $2 ZZ subset.eq ZZ$],
    [Every short exact sequence splits, @co3-thm-field-splits], [yes], [no: $0 -> ZZ ->^(* 2) ZZ -> ZZ slash 2 ZZ -> 0$],
    [Every module is projective], [yes], [no: $ZZ slash 2 ZZ$],
    [Every module is injective], [yes], [no: $ZZ$],
    [Finitely generated projective implies free], [yes, trivially], [yes, #part-ref(<ext3C-cor-projective-examples>, [Part IV's Extended Note on module theory])],
  )
]

== The structure theorem for finitely generated modules over a PID <ext3C-sec-structure>

Over a field every finitely generated module is a finite direct sum of copies of the field. Over a principal ideal domain the finitely generated modules are still classifiable, but the list is longer: free summands, and torsion summands of the form $R slash (d)$.

Throughout this section $R$ is a principal ideal domain and $M$ is a finitely generated $R$-module.

#theorem("Smith normal form")[
  Let $A$ be an $m times n$ matrix over $R$. There are invertible matrices $U in M_m (R)$ and $V in M_n (R)$ such that $U A V = D$ is diagonal, with nonzero diagonal entries $d_1, dots, d_s in R minus {0}$ followed by zeros, satisfying
  $ d_1 | d_2 | dots | d_s. $
  Here $s$ is the rank of $A$.
] <ext3C-thm-snf>

#proof[
  We induct on $min(m, n)$. If $A = 0$, the diagonal form is immediate. Otherwise swap rows and columns to place a nonzero entry $a$ in the upper-left corner. Every operation below is an invertible elementary row or column operation, so the accumulated changes have the form $U A V$ with $U$ and $V$ invertible.

  At the $k$-th stage, the previously chosen pivots occupy the first $k - 1$ diagonal positions. All swaps and combinations are made only within the remaining block, so those positions stay fixed. The reduction seeks more than a diagonal matrix: before fixing a pivot, it must also divide every entry left in that block. That stronger condition is what ultimately yields invariant factors rather than unrelated diagonal entries.

  *(Improve a pivot that fails divisibility.)* Suppose an entry $b$ in the first row or first column is not divisible by $a$. Since $R$ is a PID, the ideal $(a, b)$ has a generator $d$, and there are $r, s in R$ with $d = r a + s b$. Write $a = d a'$ and $b = d b'$; then $r a' + s b' = 1$. The matrix $M = mat(r, s; -b', a')$ has determinant $1$ and sends the selected column pair $(a, b)$ to $(d, 0)$ when applied to the two rows. For an entry in the first row, right-multiply the two selected columns by $M^T$, which has the same effect. Thus the pivot becomes $d$ and the unwanted entry becomes zero. Because $a$ does not divide $b$, $(a)$ is strictly contained in $(d)$: the pivot ideal strictly increases. Restart the reduction with this new pivot. The argument uses only the Bezout property of a PID, not a Euclidean division algorithm: the coefficients $r, s$ exist because $d$ generates $(a, b)$. The determinant condition makes the two-row or two-column operation invertible over $R$, so each replacement changes bases without changing the equivalence class of the matrix.

  *(Clear the pivot row and column.)* When $a$ divides every entry in its row and column, write each first-column entry below the pivot as $q a$ and subtract $q$ times the first row from that row. This clears the first column without changing the pivot. Then clear the first row by the analogous column operations. If $a$ divides every entry of the remaining submatrix, this pivot is ready. If not, choose an entry $b$ in that submatrix not divisible by $a$ and add its row to the first row. The first column of that row is zero, so the pivot remains $a$ while $b$ appears in the first row; the column operation above now strictly increases the pivot ideal. Restart. This extra check is essential: clearing the first row and column alone does not yet guarantee the divisibility chain. Clearing is finite and reversible: once an entry in the first column is zero, later column clearing preserves it, and the analogous statement holds for the first row. Hence a stage either finishes with a pivot dividing the entire trailing block or reaches the strict-ideal-increase step above.

  *(Termination.)* The pivot ideal can strictly increase only finitely often. Indeed, a PID satisfies the ascending chain condition on ideals: the union of an ascending chain is an ideal, hence principal, and its generator lies in one member of the chain, which must then equal the union. Between strict increases, only finitely many first-row and first-column entries need clearing. The process therefore reaches a pivot that divides every entry of the remaining submatrix. Unlike the polynomial Euclidean algorithm, a general PID need not come with a numerical degree that decreases at each step; the ascending chain condition on pivot ideals supplies the termination argument here.

  *(Induction and divisibility.)* Apply induction to that lower-right submatrix. All its entries are multiples of the first pivot, and operations confined to the submatrix preserve that property; consequently every later diagonal entry, including the next pivot, remains divisible by the first. Induction gives $d_1 | d_2 | dots | d_s$. The dimensions decrease at each stage, so the process ends with a diagonal matrix. Invertible operations preserve rank after extending scalars to the fraction field of $R$, while the rank of a diagonal matrix is its number of nonzero entries; hence this number equals the rank of $A$, and the accumulated row and column operations give the required invertible $U$ and $V$.
] <ext3C-proof-snf>

#example("Smith reduction over ZZ")[
  Let $A = mat(2, 4; 6, 8)$. One legal sequence of row and column operations gives
  $
    A = mat(2, 4; 6, 8), quad U = mat(1, 0; 3, -1), quad V = mat(1, -2; 0, 1),
    quad U A V = mat(2, 0; 0, 4).
  $
  Both matrices $U$ and $V$ are invertible over $ZZ$, and the resulting entries satisfy $2 | 4$. The example shows the two-sided nature of the reduction: rows change the target basis and columns change the generators of relations.

  To see why the pivot test on the remaining submatrix matters, start instead with $A = mat(2, 0; 0, 3)$. The first pivot $2$ divides its row and column but not the remaining entry $3$. Adding the second row to the first exposes the pair $(2, 3)$; the Bezout identity $1 = -2 + 3$ then gives a new pivot $1$. After clearing below it, one obtains
  $
    U = mat(1, 1; -3, -2), quad V = mat(-1, -3; 1, 2), quad U A V = mat(1, 0; 0, 6).
  $
  Now the divisibility condition holds. This example illustrates the step that ordinary diagonalization without pivot divisibility would miss.
]

#theorem("Structure theorem")[
  Let $R$ be a principal ideal domain and $M$ a finitely generated $R$-module. Then
  $ M tilde.equiv R^r plus.o R slash (d_1) plus.o dots plus.o R slash (d_k) $
  for some $r >= 0$ and nonzero non-units $d_1, dots, d_k in R$ with $d_1 | d_2 | dots | d_k$ (so each $R slash (d_i)$ is a nonzero torsion module). The integer $r$ and the ideals $(d_i)$ are uniquely determined by $M$; the $d_i$ are the *invariant factors* of $M$.
] <ext3C-thm-structure>

#proof-sketch[
  *A finite presentation.* Choose generators $x_1, dots, x_n$ of $M$ and let $pi : R^n -> M$ be the surjection sending the standard basis to them. The kernel $K = "ker" pi$ is a submodule of the finitely generated module $R^n$. Every ideal of a principal ideal domain is principal and hence finitely generated, so $R$ is Noetherian; a standard induction on the number of generators of a module $M' = M'' + R x$ then shows that submodules of finitely generated modules are finitely generated. (The set of coefficients $r$ with $r x + m'' in N$ is an ideal, hence finitely generated, and induction handles $N inter M''$.) So $K$ is generated by $y_1, dots, y_m$, and the matrix $A$ of the map $R^m -> R^n$ sending the standard basis to the $y_j$ gives an exact sequence
  $ R^m ->^A R^n ->^pi M -> 0. $

  *Smith normal form.* Let $U A V = D$ be as in #part-ref(<ext3C-thm-snf>, [Part IV's Extended Note on module theory]). Multiplication by the invertible matrices $U$ and $V$ is an isomorphism of the target and source of $A$, so $M tilde.equiv "coker" A tilde.equiv "coker" D$. Since $D$ is diagonal,
  $
    "coker" D \
    &= R^(n - s) plus.o R slash (d_1) plus.o dots plus.o R slash (d_s)
  $
  where $s$ is the rank of $A$ and the nonzero entries satisfy $d_1 | dots | d_s$. If $u$ of these entries are units (necessarily the first $u$, since any divisor of a unit is a unit), deleting them removes $R slash (d_i) = 0$ and leaves $k = s - u$ nonzero non-unit invariant factors (relabeled $d_1 | dots | d_k$) together with $r = n - s$.

  *Uniqueness.* The free rank is $r = dim_K (M times.o_R K)$, where $K$ is the fraction field of $R$: tensoring with $K$ kills every nonzero torsion summand $R slash (d_i)$ (since $d_i != 0$ is invertible in $K$) and turns $R^r$ into $K^r$. For the invariant factors, given any $n$-generator finite presentation $R^m ->^A R^n ->^pi M -> 0$, the *$i$-th Fitting ideal* $op("Fitt")_i (M)$ ($i >= 0$) is the ideal generated by the $(n - i) times (n - i)$ minors of $A$ (taking $R$ when $n - i <= 0$ and $(0)$ when $n - i > min(n, m)$); a standard invariance theorem (omitted in this sketch) shows that $op("Fitt")_i (M)$ depends only on $M$ and not on the chosen presentation. On the $n times m$ Smith normal form $D = op("diag")(1, dots, 1, d_1, dots, d_k, 0, dots, 0)$ (having $u$ units, $k$ nonzero non-units $d_1 | dots | d_k$, and $r = n - (u + k)$ zero rows), every $(n - i) times (n - i)$ minor vanishes when $i < r$ (as $n - i > u + k = "rank" D$), while for $i = r + j$ ($0 <= j <= k$) every *nonzero* $(u + k - j) times (u + k - j)$ minor is a product of $u + k - j$ diagonal entries from ${1, dots, 1, d_1, dots, d_k}$---so this product is divisible by $d_1 dots d_(k - j)$ because $d_1 | dots | d_k$---while every vanishing minor (such as any off-diagonal minor) already lies in $(d_1 dots d_(k - j))$, and this generator is achieved by the leading minor. Thus
  $
    op("Fitt")_i (M) = cases((0) & "for" i < r, (d_1 dots d_(k - j)) & "for" i = r + j space (0 <= j <= k), R & "for" i >= r + k) .
  $
  Because all $d_m$ are nonzero in the domain $R$, comparing $(d_1 dots d_m)$ with $(d_1 dots d_(m - 1))$ inductively recovers each ideal $(d_m)$ uniquely. Both arguments use the Smith normal form theorem above; its existence proof is included in this chapter.
] <ext3C-proof-structure>

The theorem has a second normal form, obtained by factoring each $d_i$ into prime powers and regrouping. If $d_i = product_p p^(e_(i p))$, then #part-ref(<co3-thm-chinese-remainder>, [the Chinese remainder theorem]) gives $R slash (d_i) tilde.equiv plus.o_p R slash (p^(e_(i p)))$, and collecting the summands for each prime gives
$ M tilde.equiv R^r plus.o plus.o_p (R slash (p^(e_(1 p))) plus.o dots plus.o R slash (p^(e_(k p)))). $
The prime powers of positive exponent are the *elementary divisors* of $M$. The
invariant factors and the elementary divisors determine each other, and either list
together with the free rank $r$ is a complete invariant of $M$.

#example("Two computations")[
  (a) Let $R = ZZ$ and $A = mat(2, 0; 0, 6)$. It is already diagonal with $2 | 6$, so $M = "coker" A tilde.equiv ZZ slash 2 ZZ plus.o ZZ slash 6 ZZ$. The invariant factors are $2, 6$; the elementary divisors are $2, 2, 3$, and indeed $ZZ slash 6 ZZ tilde.equiv ZZ slash 2 ZZ plus.o ZZ slash 3 ZZ$, so $M tilde.equiv (ZZ slash 2 ZZ)^2 plus.o ZZ slash 3 ZZ$.

  (b) Let $R = ZZ$ and $A = mat(2, 1; 1, 3)$, of determinant $5$. Its Smith normal form is $mat(1, 0; 0, 5)$: the entry $1$ is a greatest common divisor of the entries, and the determinant is the product of the diagonal entries up to a unit. Hence $M tilde.equiv ZZ slash 5 ZZ$, which one can also read off from the fact that $"coker" A$ is finite of order $|det A| = 5$ and has no proper nonzero subgroup to be a summand of.
] <ext3C-ex-computations>

== Two corollaries: finite abelian groups and Jordan form <ext3C-sec-corollaries>

Specializing the structure theorem to $R = ZZ$ and $R = K [x]$ produces both the classification of finite abelian groups and Jordan canonical form from a single decomposition.

#corollary("Finite abelian groups")[
  Every finite abelian group $A$ is a direct sum of cyclic groups,
  $ A tilde.equiv ZZ slash (d_1) plus.o dots plus.o ZZ slash (d_k), $
  with $d_1 | d_2 | dots | d_k$ and $d_i >= 2$; equivalently $A tilde.equiv plus.o_p A_p$ with $A_p$ a direct sum of groups $ZZ slash p^e$. Either decomposition is unique up to the order of the summands.
] <ext3C-cor-finite-abelian>

#proof[
  A finite abelian group is a finitely generated $ZZ$-module, and $ZZ$ is a principal ideal domain, so #part-ref(<ext3C-thm-structure>, [Part IV's Extended Note on module theory]) applies. The free rank is $r = dim_QQ (A times.o_ZZ QQ) = 0$ because $A$ is torsion, and each nonzero $ZZ slash (d_i)$ is finite; taking $d_i >= 2$ and discarding unit factors gives the first form. Factoring each $d_i$ into prime powers and using the Chinese remainder theorem gives the second, and uniqueness is the uniqueness in the structure theorem.
]

#example("Abelian groups of order 12")[
  The invariant-factor lists with product $12$ and divisibility $d_1 | dots | d_k$ are $(12)$ and $(2, 6)$, giving $ZZ slash 12 ZZ$ and $ZZ slash 2 ZZ plus.o ZZ slash 6 ZZ$. In elementary-divisor form these are $ZZ slash 4 ZZ plus.o ZZ slash 3 ZZ$ and $ZZ slash 2 ZZ plus.o ZZ slash 2 ZZ plus.o ZZ slash 3 ZZ$, corresponding to the two ways of writing $2$ as a sum in a partition of the exponent of $2$: $2 = 2$ and $2 = 1 + 1$. So there are exactly two abelian groups of order $12$, and the criterion that distinguishes them is whether the group has an element of order $4$.
] <ext3C-ex-order-12>

#corollary("Jordan canonical form")[
  Let $K$ be an algebraically closed field, $V$ a finite-dimensional $K$-vector space and $T : V -> V$ linear. Then $V$ has a basis in which the matrix of $T$ is a direct sum of Jordan blocks $J_e (lambda)$, the $e times e$ matrix with $lambda$ on the diagonal and $1$ on the subdiagonal. The multiset of pairs $(e, lambda)$ is determined by $T$, and two operators are similar if and only if they have the same multiset.
] <ext3C-cor-jordan>

#proof-sketch[
  By @co3-prop-polynomial-modules a $K [x]$-module structure on $V$ extending the $K$-action is the same thing as a linear operator $T$, with $x$ acting as $T$. Since $dim_K V$ is finite while $K [x]$ is infinite-dimensional over $K$, a free summand $K [x]$ is impossible, so $V$ is a torsion module; it is finitely generated because it is finite-dimensional. The structure theorem gives
  $ V tilde.equiv plus.o_i K [x] slash ((p_i (x))^(e_i)) $
  with the $p_i$ irreducible. Over an algebraically closed field each $p_i$ is $x - lambda_i$, so every summand is $K [x] slash ((x - lambda)^e)$. That summand has the $K$-basis $1, (x - lambda), dots, (x - lambda)^(e - 1)$, and in this basis multiplication by $x$, that is $T$, is the Jordan block $J_e (lambda)$: the basis vector $(x - lambda)^j$ is sent to $lambda (x - lambda)^j + (x - lambda)^(j + 1)$, with the last term absent for $j = e - 1$. Adding the bases of the summands gives the required basis of $V$, and uniqueness is the uniqueness of the elementary divisors in #part-ref(<ext3C-thm-structure>, [Part IV's Extended Note on module theory]). The required Smith normal form is proved above.
] <ext3C-proof-jordan>

Over a field that is not algebraically closed the same argument, applied to the invariant factors rather than the elementary divisors, produces the *rational canonical form*: each $d_i (x)$ contributes the companion matrix of $d_i$, and the list of invariant factors is a complete similarity invariant. This form is available over any field, which is its advantage over the Jordan form; its disadvantage is that the blocks are less transparent.

#key-idea[
  In both specializations ($R = ZZ$ and $R = K [x]$), the diagonalization step is Smith normal form; the rest extracts invariant factors from the cokernel of a diagonal matrix, splits them into prime-power summands by the Chinese remainder theorem, and picks a basis on each cyclic summand. The theorem fails over $ZZ [x]$ because $ZZ [x]$ is not a principal ideal domain: its ideal $(2, x)$ (#part-ref(<ext3C-ex-free>, [Part IV's Extended Note on module theory])) is not principal.
]

== What the theorem does not cover <ext3C-sec-limits>

Each hypothesis of #part-ref(<ext3C-thm-structure>, [Part IV's Extended Note on module theory]) is sharp; the Smith-normal-form existence proof is given above.

The PID hypothesis cannot be dropped in general. Over $R = ZZ [x]$ the finitely
generated module $R slash (2, x)$ has nonprincipal annihilator $(2, x)$, so it cannot
have the displayed decomposition: a nonzero free summand would give annihilator
$(0)$, and the annihilator of a finite sum of principal cyclic quotients is the
intersection of their defining ideals, which is principal in the unique factorization
domain $ZZ [x]$. Over a field the theorem reduces to @co3-thm-field-splits; over a
PID that is not a field, nonzero torsion summands can occur.

The module must be finitely generated. $QQ$ is a torsion-free $ZZ$-module that is not free (#part-ref(<ext3C-ex-free>, [Part IV's Extended Note on module theory]) (c)) and is not a direct sum of copies of $ZZ$; submodules of $QQ$ such as $ZZ [1 slash p] = {a slash p^n}$ are not finitely generated and are not classified by a finite list of invariant factors. The structure theorem is a statement about finitely generated modules, and the infinite-dimensional analogue in linear algebra is the subject of @ext3D.

Finally, every result from #part-ref(<ext3C-thm-structure>, [Part IV's Extended Note on module theory]) through #part-ref(<ext3C-cor-jordan>, [Part IV's Extended Note on module theory]) --- together with their applications in Chapter 4 and in Note 1 --- depends on the Smith normal form theorem, whose existence is proved above.

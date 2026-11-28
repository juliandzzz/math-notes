#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Combinatorial Species and Matroids <p12-note-species-matroids>

Core Chapters 1--3 (@dm-c-chapter, @dm-g-chapter, @dm-a-chapter) develop two pillars of discrete mathematics: *exponential generating functions* for labeled structures, and *spanning trees, greedy optimization, and linear/graphic independence*. Each hides a unifying structural language. Joyal's *combinatorial species* lift formal power-series identities from numbers to *functors* on finite sets and bijections, explaining why addition, multiplication, differentiation, and composition of EGFs correspond to exact combinatorial operations. Independently, Whitney's *matroids* isolate the single exchange axiom shared by forests in a graph and linearly independent columns of a matrix, characterizing precisely when the greedy algorithm is optimal and unifying planar graph duality with orthogonal complements in linear algebra.

== Joyal's Combinatorial Species and Decategorification <p12-sm-sec-species>

#definition("Combinatorial species and exponential generating function")[
  Let $op("FinSet")^(tilde.equiv)$ be the groupoid whose objects are finite sets and whose morphisms are bijections. A *combinatorial species* is a functor $F : op("FinSet")^(tilde.equiv) -> op("FinSet")$. For each finite set $U$, $F[U]$ is the finite set of *$F$-structures* on the label set $U$, and each bijection $sigma : U tilde.equiv V$ induces a *transport of structure* $F[sigma] : F[U] tilde.equiv F[V]$.
  Because $|F[U]|$ depends only on $|U| = n$, we put $f_n := |F[{1, dots, n}]|$ and define the *exponential generating function* (EGF) of $F$ as the formal power series
  $
    F(x) := sum_(n=0)^infinity f_n x^n / n! in QQ[[x]].
  $
] <p12-sm-def-species>

#definition("Categorical operations on species")[
  For combinatorial species $F$ and $G$, define new species on every finite set $U$ by:
  + *(Sum)* $(F + G)[U] := F[U] union.sq G[U]$;
  + *(Product)* $(F dot G)[U] := union.sq_(A subset.eq U) F[A] times G[U without A]$ (an ordered partition of $U$ into an $F$-part and a $G$-part);
  + *(Derivative)* $F'[U] := F[U union.sq {*}]$ (an $F$-structure on the enlarged label set, with $*$ distinguished);
  + *(Substitution / composition, when $G[emptyset] = emptyset$)* $(F compose G)[U] := union.sq_(pi in op("Part")(U)) F[pi] times product_(B in pi) G[B]$ (partition $U$ into nonempty blocks $pi$, place a $G$-structure on each block, and an $F$-structure on the set of blocks).
] <p12-sm-def-ops>

#theorem("Decategorification: species operations match EGF algebra")[
  Passing from a species $F$ to its exponential generating function $F(x) in QQ[[x]]$ preserves all four operations:
  $
    (F + G)(x) = F(x) + G(x), quad (F dot G)(x) = F(x) G(x),
  $
  $
    (F')(x) = dif / (dif x) F(x), quad (F compose G)(x) = F(G(x)) quad (G[emptyset] = emptyset).
  $
] <p12-sm-thm-egf-hom>

#proof[
  For $|U| = n$: $|(F + G)[U]| = |F[U]| + |G[U]|$ gives $(F + G)(x) = F(x) + G(x)$. For product, summing over all $binom(n, k)$ subsets $A subset.eq U$ of size $k$ gives $|(F dot G)[U]| = sum_(k=0)^n binom(n, k) f_k g_(n-k)$, so dividing by $n!$ gives the Cauchy product $sum_(k=0)^n (f_k slash k!) (g_(n-k) slash (n-k)!)$, which is the coefficient of $x^n$ in $F(x) G(x)$. For the derivative, $|F'[U]| = |F[U union.sq {*}]| = f_(n+1)$, so $sum_(n >= 0) f_(n+1) x^n slash n! = dif / (dif x) sum_(m >= 0) f_m x^m slash m! = F'(x)$. For substitution, grouping partitions $pi$ of $U$ into $k$ nonempty blocks by ordering the blocks and dividing by $k!$ yields
  $
    |(F compose G)[U]| = sum_(k=0)^n f_k / k! sum_(n_1 + dots + n_k = n, n_i >= 1) n! / (n_1 ! dots n_k !) g_(n_1) dots g_(n_k),
  $
  which upon dividing by $n!$ is precisely $[x^n] sum_(k=0)^infinity (f_k slash k!) G(x)^k = [x^n] F(G(x))$.
] <p12-sm-proof-egf-hom>

#example("Permutations, set partitions, and rooted trees as species equations")[
  Let $E$ be the *set species* ($E[U] = {*}$, $E(x) = e^x$), $E_+$ nonempty sets ($E_+ (x) = e^x - 1$), $L$ linear orders ($L[U] = op("Bij")([|U|], U)$, $L(x) = 1 slash (1 - x)$), $C$ cyclic orders ($C(x) = ln(1 slash (1 - x))$), and $S$ permutations ($S(x) = 1 slash (1 - x)$).
  - Every permutation decomposes uniquely into a set of disjoint cycles: $S tilde.equiv E compose C$, which decategorifies to $1 slash (1 - x) = exp(ln(1 slash (1 - x)))$!
  - Set partitions are sets of nonempty sets: $op("Part") tilde.equiv E compose E_+$, yielding the Bell-number EGF $exp(e^x - 1)$ immediately!
  - Rooted labeled trees $A$ satisfy $A tilde.equiv X dot (E compose A)$ (a root vertex times a set of rooted subtrees), giving the functional equation $A(x) = x e^(A(x))$ whose Lagrange inversion yields Cayley's formula $n^(n-1)$ (@dm-c-chapter)!
] <p12-sm-ex-species>

== Matroids: Abstracting Independence, Duality, and Greedy Optimality <p12-sm-sec-matroids>

#definition("Matroid, bases, circuits, and rank")[
  A *(finite) matroid* $M = (E, cal(I))$ consists of a finite *ground set* $E$ and a collection $cal(I) subset.eq 2^E$ of *independent sets* satisfying:
  + *(Nonempty)* $emptyset in cal(I)$;
  + *(Hereditary)* if $I in cal(I)$ and $J subset.eq I$, then $J in cal(I)$;
  + *(Augmentation / exchange)* if $I, J in cal(I)$ and $|J| < |I|$, then there exists $e in I without J$ such that $J union {e} in cal(I)$.
  A maximal independent set is a *basis* (forming the family $cal(B)(M)$); a minimal dependent set is a *circuit*; the *rank function* $r_M : 2^E -> NN$ is $r_M (A) := max {|I| : I subset.eq A, I in cal(I)}$.
] <p12-sm-def-matroid>

#example("Graphic and linear (vector) matroids")[
  + *(Linear matroid)* Let $E$ be a finite family of vectors in a vector space $V$ over a field $k$, and let $cal(I)$ be the linearly independent subsets of $E$. The Steinitz exchange lemma (#part-ref(<co3-unit-modules>, [Part IV Chapter 3])) is precisely axiom (3).
  + *(Graphic matroid)* Let $G = (V, E)$ be a finite graph, allowing parallel edges and loops (@dm-g-chapter), and let $cal(I)$ be the acyclic edge subsets (*forests*) of $G$. Then $M(G) = (E, cal(I))$ is a matroid whose bases are maximal spanning forests (spanning trees when $G$ is connected). Its circuits are cycles, including a single loop or a pair of parallel edges, and its rank is $r(A) = |V| - c(V, A)$ (vertices minus connected components).
] <p12-sm-ex-graphic-linear>

#theorem("Equicardinality of bases and submodularity of rank")[
  In every finite matroid $M = (E, cal(I))$:
  + all bases $B_1, B_2 in cal(B)(M)$ have the same cardinality $|B_1| = |B_2| = r_M (E)$;
  + the rank function $r_M$ is *submodular*: for all $A, B subset.eq E$,
    $
      r_M (A union B) + r_M (A inter B) <= r_M (A) + r_M (B).
    $
] <p12-sm-thm-basis-card>

#proof[
  If $|B_1| < |B_2|$, augmentation produces $e in B_2 without B_1$ with $B_1 union {e} in cal(I)$, contradicting maximality of $B_1$. For submodularity, let $I_0$ be a maximal independent subset of $A inter B$ (so $|I_0| = r_M (A inter B)$). Extend $I_0$ by augmentation to a maximal independent subset $I_1$ of $A union B$ (so $|I_1| = r_M (A union B)$). Then $I_1 inter A subset.eq A$ is independent, so $|I_1 inter A| <= r_M (A)$, and $I_1 inter B subset.eq B$ is independent, so $|I_1 inter B| <= r_M (B)$. Since $(I_1 inter A) union (I_1 inter B) = I_1$ and $(I_1 inter A) inter (I_1 inter B) = I_1 inter (A inter B) = I_0$ (by maximality of $I_0$ in $A inter B$), inclusion--exclusion gives
  $
    r_M (A union B) + r_M (A inter B) = |I_1| + |I_0| = |I_1 inter A| + |I_1 inter B| <= r_M (A) + r_M (B).
  $
] <p12-sm-proof-basis-card>

#theorem("Matroid duality")[
  For any finite matroid $M = (E, cal(I))$ with bases $cal(B)(M)$, the complemented family $cal(B)^* := {E without B : B in cal(B)(M)}$ is the set of bases of a matroid $M^*$ on $E$ (the *dual matroid*), with rank function $r_(M^*)(A) = |A| + r_M (E without A) - r_M (E)$ and $(M^*)^* = M$. For a plane graph $G$ with geometric dual $G^*$ (allowing loops and parallel edges), $M(G)^* tilde.equiv M(G^*)$; for a linear code $C subset.eq k^n$, duality corresponds to the orthogonal complement $C^perp$.
] <p12-sm-thm-dual>

#theorem("Rado\u{2013}Edmonds greedy characterization of matroids")[
  Let $cal(I) subset.eq 2^E$ be a nonempty hereditary family on a finite set $E$. For any weight function $w : E -> RR_(>= 0)$, the *greedy algorithm* sorts $E$ in nonincreasing order $w(e_1) >= dots >= w(e_m)$, initializes $I = emptyset$, and adds $e_k$ to $I$ whenever $I union {e_k} in cal(I)$. Then the greedy algorithm outputs a maximum-weight set in $cal(I)$ for *every* weight function $w : E -> RR_(>= 0)$ if and only if $(E, cal(I))$ is a matroid.
] <p12-sm-thm-greedy>

#proof[
  ($==>$) Suppose $I, J in cal(I)$ violate augmentation: $|J| < |I|$, yet $J union {e} in.not cal(I)$ for every $e in I without J$. Assign weights $w(e) = 1 + epsilon$ for $e in J$ (with $0 < epsilon < 1 slash |J|$), $w(e) = 1$ for $e in I without J$, and $w(e) = 0$ elsewhere. The greedy algorithm first selects all of $J$, then cannot add any element of $I without J$, finishing with weight $|J|(1 + epsilon) < |J| + 1 <= |I| <= w(I)$---so greedy fails.

  ($<==$) Let $I = {a_1, dots, a_k}$ (in greedy selection order, $w(a_1) >= dots >= w(a_k)$) be the greedy output, and let $J = {b_1, dots, b_ell} in cal(I)$ ($w(b_1) >= dots >= w(b_ell)$) be any independent set. By augmentation, $I$ is maximal, so $k >= ell$ (otherwise $I$ could be augmented from $J$). Suppose for contradiction that $w(a_r) < w(b_r)$ for some first index $r <= ell$. Apply augmentation to $I_(r-1) = {a_1, dots, a_(r-1)}$ and $J_r = {b_1, dots, b_r}$ (size $r > r - 1$): there exists $b_j in J_r without I_(r-1)$ such that $I_(r-1) union {b_j} in cal(I)$. Because $w(b_j) >= w(b_r) > w(a_r)$, the greedy algorithm inspected $b_j$ *before* $a_r$ and would have added $b_j$ instead of $a_r$, contradiction! Hence $w(a_r) >= w(b_r)$ for all $1 <= r <= ell$, giving $w(I) >= w(J)$.
] <p12-sm-proof-greedy>

#reference-note[
  See A. Joyal, "Une th#("\u{00E9}")orie combinatoire des s#("\u{00E9}")ries formelles," *Adv. Math.* 42 (1981); F. Bergeron, G. Labelle, and P. Leroux, *Combinatorial Species and Tree-like Structures* (1998); and J. Oxley, *Matroid Theory* (2nd ed., 2011). The Lean 4 companion module `DiscreteMathematics.SpeciesAndMatroids` formalizes #ref(<p12-sm-def-species>)--@p12-sm-thm-greedy directly against `Mathlib.Combinatorics.Matroid`.
]

== Exercises <p12-sm-sec-exercises>

#exercise("Species proof of the derangement formula")[
  Write the species isomorphism $S tilde.equiv E dot D$ (every permutation splits uniquely into its fixed points and a derangement $D$ on the remaining elements), apply @p12-sm-thm-egf-hom to obtain $D(x) = e^(-x) slash (1 - x)$, and extract the closed formula for the number of derangements of $[n]$.
] <p12-sm-exer-derangements>

#exercise("Uniform matroids and their duals")[
  For $0 <= k <= n$, verify that $U_(k, n) = ([n], {I subset.eq [n] : |I| <= k})$ is a matroid, compute its rank function and circuits, and prove that $(U_(k, n))^* = U_(n-k, n)$.
] <p12-sm-exer-uniform>

#exercise("Why maximum-weight matching is not a matroid")[
  Show by a 4-vertex path $P_4$ with weights $(2, 3, 2)$ that the family of *matchings* of a graph fails the matroid augmentation axiom and that the greedy algorithm fails to find the maximum-weight matching.
] <p12-sm-exer-matching>

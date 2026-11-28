#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/parts/04-algebra-representation/lib.typ": reading-guide

= Finite Groups, Solvability, and Radicals <ext3A>

The first isomorphism theorem reduces a group to a normal subgroup and a
quotient, but does not guarantee that nontrivial proper normal subgroups exist.
For a finite group, orbit--stabilizer counting on conjugacy classes and
$p$-element subsets yields the class equation, Cauchy's theorem, and the Sylow
theorems, forcing normal subgroups for many orders while isolating simple
groups such as $A_5$. Finite abelian groups decompose uniquely into cyclic
factors, and the derived series yields the solvability criterion that
separates radical field extensions from the general quintic.

#reading-guide((
  ([Conjugacy and the class equation], [#("\u{00A7}")14.2], [---], [---]),
  ([Cauchy's theorem and groups of prime power order], [#("\u{00A7}")15.1], [---], [---]),
  ([The Sylow theorems], [#("\u{00A7}")15.1--15.2], [---], [---]),
  ([Groups of order $p q$ and the simplicity of $A_5$], [#("\u{00A7}")15.2], [---], [---]),
  ([Finite abelian groups], [#("\u{00A7}")13.1], [---], [---]),
  ([Solvable groups], [#("\u{00A7}")13.2], [---], [---]),
))

== Conjugacy and the Class Equation <ext3A-sec-class>

Throughout the note $G$ is a finite group, $|G|$ is its order, and $Z(G)$ is its
center.

#recall("Conjugacy classes and centralizers")[
  By @co3-sec-actions, $G$ acts on itself by conjugation $g dot x = g x g^(-1)$, whose orbits partition $G$ into *conjugacy classes*, written $"Cl"(x) = {g x g^(-1) : g in G}$. As in @co3-thm-class-equation, the *centralizer* $C_G (x) = {g in G : g x = x g}$ is the stabilizer subgroup of $x$ under conjugation.
]

#recall("Class size")[
  For a finite group $G$ acting on itself by conjugation, the orbit of $x in G$ is $"Cl"(x)$ and its stabilizer is $C_G (x)$ (since $g x g^(-1) = x$ iff $g x = x g$). By @co3-thm-orbit-stabilizer (and @co3-lem-orbit-stabilizer-bijection), $abs("Cl"(x)) = [G : C_G (x)] = |G| slash abs(C_G (x))$, which divides $|G|$.
] <ext3A-lem-class-size>

#recall("The class equation")[
  By @co3-thm-class-equation, for a finite group $G$ with representatives $x_1, dots, x_r$ of the non-singleton conjugacy classes,
  $ |G| = abs(Z(G)) + sum_(i = 1)^r [G : C_G (x_i)], $
  where each index $[G : C_G (x_i)] = abs("Cl"(x_i)) > 1$ divides $|G|$ by @ext3A-lem-class-size.
]

The class equation (@co3-thm-class-equation) forces nontrivial centers in
$p$-groups because every non-singleton conjugacy class has size divisible by $p$.

#corollary("The center of a p-group is nontrivial")[
  Let $p$ be a prime and $G$ a finite group of order $p^n$ with $n >= 1$. Then
  $Z(G) != {1}$, and $p$ divides $abs(Z(G))$.
] <ext3A-cor-center>

#proof[
  Every term $[G : C_G (x_i)]$ in the class equation is a power of $p$, since it
  divides $p^n$, and it is greater than $1$, so it is divisible by $p$. The left
  side $p^n$ is divisible by $p$, hence so is
  $
    abs(Z(G)) = |G| - sum_i [G : C_G (x_i)].
  $
  In particular $abs(Z(G)) >= p$, so the center contains a nonidentity element.
]

== Cauchy's Theorem and Groups of Prime Power Order <ext3A-sec-cauchy>

#theorem("Cauchy's theorem")[
  Let $p$ be a prime dividing the order of a finite group $G$. Then $G$ contains
  an element of order $p$.
] <ext3A-thm-cauchy>

#proof[
  First let $G$ be abelian, and argue by induction on $|G|$. Choose $a != 1$; if $p$
  divides the order of $a$, a power of $a$ has order $p$. Otherwise $lr(chevron.l  a  chevron.r)$ has order
  prime to $p$, so $p$ divides $abs(G slash lr(chevron.l  a  chevron.r))$ by Lagrange, and the quotient has
  smaller order; by induction choose $g lr(chevron.l  a  chevron.r)$ of order $p$ in it. Let $m$ be the order
  of $a$. Then $(g lr(chevron.l  a  chevron.r))^p = lr(chevron.l  a  chevron.r)$ gives $g^p in lr(chevron.l  a  chevron.r)$, hence $g^(p m) = 1$, so the
  order of $g$ divides $p m$; and $p$ divides the order of $g$, because the order of
  the image $g lr(chevron.l  a  chevron.r)$ divides it. As $p divides.not m$, the order of $g$ is $p d$ with $d$ prime
  to $p$ (and $d | m$), so $g^d$ has order $p$.

  For general $G$ argue by induction on $|G|$ using the class equation. If $p$ divides
  $abs(Z(G))$, then $Z(G)$ is a finite abelian group whose order is divisible by $p$,
  and the abelian case gives an element of order $p$. Otherwise $p divides.not abs(Z(G))$;
  in the class equation some $[G : C_G (x_i)]$ is not divisible by $p$, so $p$ divides
  $abs(C_G (x_i))$, and $C_G (x_i)$ is a proper subgroup because $x_i$ is not central.
  Then induction applies to $C_G (x_i)$, which has smaller order.
]

#corollary("Groups of order p squared are abelian")[
  Let $p$ be a prime and $G$ a finite group of order $p^2$. Then $G$ is abelian,
  and either $G tilde.equiv ZZ slash p^2 ZZ$ or $G tilde.equiv ZZ slash p ZZ times ZZ slash p ZZ$.
] <ext3A-cor-p2-abelian>

#proof[
  By @ext3A-cor-center the center has order divisible by $p$, so $abs(Z(G))$ is $p$ or
  $p^2$. If it is $p^2$ then $G$ is abelian. Otherwise $G slash Z(G)$ has order $p$, so
  it is cyclic, generated by some class $g Z(G)$. Every element of $G$ is then
  $g^i z$ with $z in Z(G)$, and any two such elements commute:
  $g^i z dot g^j z' = g^(i + j) z z' = g^j z' dot g^i z$. Hence $G$ is abelian, and then
  $abs(Z(G)) = p^2$, contradicting the assumption. So $G$ is abelian.

  If $G$ has an element of order $p^2$ it is cyclic. Otherwise every nonidentity element
  has order $p$; choose $a != 1$, then choose $b in.not lr(chevron.l  a  chevron.r)$, which is possible because
  $lr(chevron.l  a  chevron.r)$ has $p$ elements and $G$ has $p^2$. The subgroup $lr(chevron.l  a, b  chevron.r)$ is abelian (already
  proved) and contains $lr(chevron.l  a  chevron.r)$ properly, hence is all of $G$, and the map
  $(i, j) |-> a^i b^j$ is an isomorphism $ZZ slash p ZZ times ZZ slash p ZZ -> G$: it is
  surjective, and both sides have $p^2$ elements.
]

#recall("Groups of prime order are cyclic")[
  By @co3-cor-lagrange-consequences, every group $G$ of prime order $p$ is cyclic ($G = lr(chevron.l a chevron.r)$ for any $a != 1$); applying @co3-thm-first-iso to $i |-> a^i : ZZ -> G$ (which has kernel $p ZZ$) yields $G tilde.equiv ZZ slash p ZZ$.
] <ext3A-cor-prime-cyclic>

== The Sylow Theorems <ext3A-sec-sylow>

Write $|G| = p^a m$ with $p divides.not m$ and $a >= 1$.

#definition("p-subgroup, Sylow p-subgroup")[
  A *$p$-subgroup* of $G$ is a subgroup whose order is a power of $p$. A *Sylow
  $p$-subgroup* is a $p$-subgroup of order $p^a$, the largest power of $p$ dividing
  $|G|$. The set of Sylow $p$-subgroups is denoted $"Syl"_p (G)$ and its cardinality
  by $n_p$.
] <ext3A-def-sylow>

Cauchy's theorem yields a subgroup of order $p$, whereas constructing a full
subgroup of order $p^a$ via left translation on $p^a$-element subsets of $G$
requires the binomial congruence below.

#lemma("A binomial coefficient not divisible by p")[
  Let $p$ be a prime and $a, m$ positive integers with $p divides.not m$. Then $p$ does
  not divide $binom(p^a m, p^a)$.
] <ext3A-lem-binomial>

#proof[
  Work in $FF_p [x]$. The identity $(u + v)^p = u^p + v^p$ in characteristic $p$
  iterates to $(1 + x)^(p^a) = 1 + x^(p^a)$, since every intermediate binomial
  coefficient is divisible by $p$. Raising to the $m$-th power,
  $ (1 + x)^(p^a m) = (1 + x^(p^a))^m . $
  The coefficient of $x^(p^a)$ on the left is $binom(p^a m, p^a)$ and on the right is
  $m$, so $binom(p^a m, p^a) equiv m mod p$. Since $p divides.not m$, the coefficient is not
  divisible by $p$.
]

#theorem("Sylow I: existence")[
  Let $p$ be a prime and $|G| = p^a m$ with $p divides.not m$ and $a >= 1$. Then $G$ has a
  subgroup of order $p^a$.
] <ext3A-thm-sylow-existence>

#proof[
  Let $X$ be the set of subsets of $G$ with exactly $p^a$ elements. Its cardinality is
  $binom(p^a m, p^a)$, which is not divisible by $p$ by @ext3A-lem-binomial. The group
  $G$ acts on $X$ by left translation, $g dot S = g S$. By @co3-thm-orbit-stabilizer,
  the orbit of $S$ has size $[G : "Stab"(S)]$. Since the orbits partition $X$ and
  $abs(X)$ is not divisible by $p$, some orbit has size prime to $p$. Choose $S$ in
  that orbit and put $H = "Stab"(S)$; by definition, $h S = S$ for every $h in H$.

  Fix $s in S$. The map $H -> S$, $h |-> h s$, is injective, since
  $h s = h' s$ implies $h^(-1) h' s = s$, and right cancellation gives $h = h'$.
  Thus $abs(H) <= abs(S) = p^a$.

  By @co3-thm-orbit-stabilizer the orbit of $S$ has size
  $[G : H] = |G| slash abs(H) = p^a m slash abs(H)$, and that size is prime to
  $p$. Therefore $p^a$ divides $abs(H)$. Together, $abs(H) = p^a$, so $H$ is a
  Sylow $p$-subgroup.
]

#theorem("Sylow II: conjugacy")[
  Let $P$ and $Q$ be Sylow $p$-subgroups of a finite group $G$. Then $P$ and $Q$ are
  conjugate: $P = g Q g^(-1)$ for some $g in G$. In particular the Sylow
  $p$-subgroups form a single conjugacy class.
] <ext3A-thm-sylow-conjugacy>

#proof[
  Let $P$ act on the set $G slash Q$ of left cosets of $Q$ by left translation. The
  number of cosets is $[G : Q] = p^a m slash p^a = m$, which is prime to $p$. Every
  orbit has size $[P : "Stab"(g Q)]$, a power of $p$. A disjoint union of sets whose
  sizes are powers of $p$ has size prime to $p$ only if some orbit has size $1$. So
  there is a coset $g Q$ fixed by $P$: for every $h in P$, $h g Q = g Q$, that is,
  $g^(-1) h g in Q$. Hence $g^(-1) P g subset.eq Q$, and since both sides have order
  $p^a$, equality holds and $P = g Q g^(-1)$.
]

#theorem("Sylow III: the congruence conditions")[
  Let $P$ be a Sylow $p$-subgroup of $G$. Then the number $n_p$ of Sylow
  $p$-subgroups satisfies $n_p = [G : N_G (P)]$, hence $n_p$ divides $m = |G| slash p^a$,
  and $n_p equiv 1 mod p$. Moreover $P lt.closed.eq G$ if and only if $n_p = 1$.
] <ext3A-thm-sylow-count>

#proof[
  By @ext3A-thm-sylow-conjugacy, $G$ acts transitively on $"Syl"_p (G)$ by conjugation,
  so $n_p$ is the size of the orbit of $P$; the stabilizer of $P$ is its normalizer
  $N_G (P)$ by definition of normality. Hence $n_p = [G : N_G (P)]$, which divides
  $[G : P] = m$ because $P subset.eq N_G (P)$.

  For the congruence, let $P$ act on $"Syl"_p (G)$ by conjugation. Every orbit has size
  dividing $abs(P) = p^a$, so an orbit is either a single point or has size divisible by
  $p$. A fixed point is a Sylow subgroup $Q$ with $P subset.eq N_G (Q)$. In
  $N_G (Q)$, both $P$ and $Q$ are Sylow $p$-subgroups --- they have order $p^a$ and lie in
  a group whose order is divisible by $p^a$ --- so by @ext3A-thm-sylow-conjugacy applied
  inside $N_G (Q)$ they are conjugate there; but every conjugate of $Q$ in $N_G (Q)$ is
  $Q$ itself. Hence $P = Q$. The only fixed point is $P$, so
  $ n_p equiv 1 mod p. $

  Finally, $n_p = 1$ means that $P$ is the unique Sylow $p$-subgroup, which is exactly
  $P lt.closed.eq G$, since conjugates of a normal subgroup are itself and every conjugate of $P$
  is again a Sylow $p$-subgroup.
]

== Applications <ext3A-sec-applications>

If $m > 1$ and the conditions $n_p equiv 1 mod p$ and $n_p | m$ of
@ext3A-thm-sylow-count force $n_p = 1$, the unique Sylow $p$-subgroup is proper
and nontrivial, so $G$ is not simple.

#theorem("Groups of order pq")[
  Let $p < q$ be primes and let $G$ be a group of order $p q$. Then $G$ has a normal
  Sylow $q$-subgroup. If $p divides.not (q - 1)$, then $G$ is cyclic, isomorphic to
  $ZZ slash p q ZZ$. If $p | (q - 1)$, then there is a nonabelian group of order
  $p q$, and every group of that order is either cyclic or of that isomorphism type.
] <ext3A-thm-order-pq>

#proof[
  Let $n_q$ be the number of Sylow $q$-subgroups. By @ext3A-thm-sylow-count,
  $n_q equiv 1 mod q$ and $n_q$ divides $p$. Since $n_q in {1, p}$ and $p < q$, the
  congruence $p equiv 1 mod q$ is impossible, so $n_q = 1$: the Sylow $q$-subgroup $Q$
  is normal. Symmetrically $n_p in {1, q}$, with $n_p equiv 1 mod p$.

  If $p divides.not (q - 1)$ then $q - 1$ is not divisible by $p$, so $n_p = 1$ as well, and the Sylow
  $p$-subgroup $P$ is normal. The intersection $P inter Q$ is trivial because the orders
  are coprime; since $P$ and $Q$ are both normal and commute elementwise
  ($x y x^(-1) y^(-1) in P inter Q = {1}$ for $x in P$, $y in Q$), the map
  $(x, y) |-> x y$ is an isomorphism $P times Q -> G$. As $P tilde.equiv ZZ slash p ZZ$ and
  $Q tilde.equiv ZZ slash q ZZ$ by @ext3A-cor-prime-cyclic, and $gcd(p, q) = 1$, the product is
  cyclic of order $p q$.

  Now suppose $p | (q - 1)$. For any Sylow $p$-subgroup $P$, we have $P inter Q = {1}$
  and $Q P = G$ by counting, so $G$ is the semidirect product of $Q$ by $P$,
  with action given by conjugation. The trivial action gives the cyclic group.
  The automorphism group of $Q$ identifies with $FF_q^times$, by sending the
  automorphism that raises a generator to its $u$-th power to $u$. Since $p | (q - 1)$,
  Cauchy gives a subgroup of order $p$ in $FF_q^times$, hence a nontrivial action
  and a nonabelian semidirect product. Every nontrivial action embeds $P$ as an
  order-$p$ subgroup, which is unique: the $p$ elements of any such subgroup are
  roots of $x^p - 1$, and there are at most $p$ such roots. Thus any two nontrivial
  actions differ by an automorphism of $P$. Relabeling $P$ by that automorphism
  gives an isomorphism between the two semidirect products.
]

For $|G| = 60 = 2^2 dot 3 dot 5$, the Sylow congruences permit $n_5 = 6$,
$n_3 = 10$, and $n_2 = 5$ without forcing any $n_p = 1$, so Sylow counting alone
does not decide simplicity. Instead, $A_5$ yields directly to its conjugacy-class sizes:
every normal subgroup is a union of conjugacy classes containing the identity.

#proposition("The alternating group A5 is simple")[
  The alternating group $A_5$ has no nontrivial proper normal subgroup.
] <ext3A-prop-a5-simple>

#proof[
  The strategy is to determine the sizes of all conjugacy classes of $A_5$ via centralizers
  ($abs("Cl"_(A_5)(x)) = [A_5 : C_(A_5)(x)]$) and check that $1$ plus a sum of nontrivial
  class sizes can divide $60$ only when the sum equals $1$ or $60$.

  Partition the $60$ even permutations of $S_5$ by cycle type:
  - *Identity:* $1$ element, forming a conjugacy class of size $1$.
  - *Double transpositions $(a b)(c d)$:* there are $(1 slash 2) binom(5, 2) binom(3, 2) = 15$
    such elements, all conjugate in $S_5$. The centralizer of $(1 2)(3 4)$ in $S_5$ has
    order $120 slash 15 = 8$ and contains the odd transposition $(1 2)$, so its intersection
    with $A_5$ has order $4$. Thus all $15$ form a single $A_5$-conjugacy class of size
    $60 slash 4 = 15$.
  - *$3$-cycles $(a b c)$:* there are $binom(5, 3) dot 2 = 20$ elements, all conjugate in
    $S_5$. The centralizer of $(1 2 3)$ in $S_5$ has order $120 slash 20 = 6$ and contains the
    odd transposition $(4 5)$, so its centralizer in $A_5$ has order $3$. Thus all $20$ form
    a single $A_5$-conjugacy class of size $60 slash 3 = 20$.
  - *$5$-cycles $(a b c d e)$:* there are $4! = 24$ elements, forming one conjugacy class in
    $S_5$. For any $5$-cycle $sigma$, $abs(C_(S_5)(sigma)) = 120 slash 24 = 5$, forcing
    $C_(S_5)(sigma) = lr(chevron.l sigma chevron.r) <= A_5$ (since every power of $sigma$ is
    even). Hence $C_(A_5)(sigma) = lr(chevron.l sigma chevron.r)$ has order $5$, and the
    $A_5$-conjugacy class of $sigma$ has size $60 slash 5 = 12$. The $24$ five-cycles
    therefore split into two $A_5$-conjugacy classes of size $12$ each.

  Now let $N lt.closed.eq A_5$ be any normal subgroup. Since $N$ contains the identity and is
  closed under $A_5$-conjugation, $N$ is a union of conjugacy classes, so $abs(N)$ both
  divides $60$ and equals $1$ plus the sum of the sizes of some of the four nontrivial
  conjugacy classes, whose sizes are $15, 20, 12, 12$. If no classes are chosen, then
  $abs(N) = 1$. Otherwise $abs(N) >= 1 + 12 = 13$, so the only divisors of $60$ available
  are $15, 20, 30, 60$, requiring the sum to be in ${14, 19, 29, 59}$. However, every singleton size is $12, 15,$ or
  $20$; every sum of two elements is $24, 27, 32,$ or $35$; and any sum of three or four
  elements is at least $12 + 12 + 15 = 39$. Hence no subset sums to $14, 19,$ or $29$,
  leaving only $abs(N) = 1$ or $abs(N) = 60$. Thus $A_5$ is simple.
]

The same Sylow and class-size constraints show that $A_5$ is the smallest
nonabelian simple group; its non-solvability makes the quintic unsolvable in
the Galois chapter (Core Chapter 4).

== Finite Abelian Groups <ext3A-sec-abelian>

#theorem("Structure of finite abelian groups")[
  Let $G$ be a finite abelian group. Then there are integers
  $d_1, dots, d_k >= 2$ with $d_1 | d_2 | dots | d_k$ and
  $ G tilde.equiv ZZ slash d_1 ZZ times dots times ZZ slash d_k ZZ . $
  The $d_i$ are the *invariant factors* of $G$ and are determined by $G$. Equivalently,
  $G$ is a direct product of cyclic groups of prime power order, the *elementary
  divisors*, again uniquely determined up to order.
] <ext3A-thm-finite-abelian>

#proof-sketch[
  This finite-abelian group classification is the $R = ZZ$ case of the module structure theorem over a PID, proved via Smith normal form in @ext3C-thm-structure. Its group formulation is @ext3C-cor-finite-abelian; there is no separate induction proof here.
]

The invariant factor form is the one used in computations: every finite abelian group
appears once, up to isomorphism, as a product of cyclic groups whose orders form a
divisibility chain. For example, $ZZ slash 4 ZZ times ZZ slash 4 ZZ$ (invariant factors
$4 | 4$) and $ZZ slash 2 ZZ times ZZ slash 8 ZZ$ (invariant factors $2 | 8$) are
non-isomorphic groups of order $16$ --- only the second has an element of order $8$ ---
whereas at order $12$ the two isomorphism types are
$ZZ slash 12 ZZ tilde.equiv ZZ slash 4 ZZ times ZZ slash 3 ZZ$ (invariant factor $12$; elementary
divisors $4, 3$) and
$
  ZZ slash 2 ZZ times ZZ slash 6 ZZ \
  &tilde.equiv ZZ slash 2 ZZ times ZZ slash 2 ZZ times ZZ slash 3 ZZ
$
(invariant factors $2 | 6$; elementary divisors $2, 2, 3$).

== Solvable Groups <ext3A-sec-solvable>

The derived subgroup measures how far a group is from being abelian; iterating it
produces the invariant that the Galois chapter (Core Chapter 4) uses to decide
solvability by radicals.

#definition("Derived subgroup, derived series, solvable group")[
  The *derived subgroup* of $G$ is $[G, G]$, the subgroup generated by all commutators
  $x y x^(-1) y^(-1)$. The *derived series* is
  $ G = G^((0)) supset.eq G^((1)) supset.eq G^((2)) supset.eq dots $ with $G^((i + 1)) = [G^((i)), G^((i))]$.
  The group $G$ is *solvable* if $G^((n)) = {1}$ for some $n$.
] <ext3A-def-solvable>

#proposition("Properties of solvable groups")[
  (a) Every abelian group is solvable. (b) Subgroups and quotients of solvable groups
  are solvable. (c) $G$ is solvable if and only if there is a chain
  $G = G_0 supset.eq G_1 supset.eq dots supset.eq G_n = {1}$ with each $G_(i + 1) lt.closed.eq G_i$ and $G_i slash G_(i + 1)$
  abelian. (d) $S_3$ and $S_4$ are solvable, and $A_5$ is not.
] <ext3A-prop-solvable>

#proof[
  (a) If $G$ is abelian then $[G, G] = {1}$, so the series reaches ${1}$ at step $1$.
  (b) A commutator of elements of a subgroup is a commutator in $G$, so
  $[H, H] <= [G, G]$ for $H <= G$; induction gives $H^((i)) <= G^((i))$, so the derived
  series of $H$ reaches ${1}$ no later than that of $G$. For a quotient,
  $[G slash N, G slash N]$ is generated by the classes of commutators, hence is the image
  of $[G, G]$; inductively $G^((i)) N slash N$ is the $i$-th derived subgroup of the
  quotient, so it becomes trivial when $G^((i)) <= N$. (c) If the series is given, the
  quotient $G_i slash G_(i + 1)$ abelian means $[G_i, G_i] <= G_(i + 1)$, so
  $G^((i)) <= G_i$ and the derived series reaches ${1}$; the converse is the case
  $G_i = G^((i))$. (d) For $S_3$, the derived subgroup is $A_3$ and $[A_3, A_3] = {1}$.
  For $S_4$, the series $S_4 supset.eq A_4 supset.eq V_4 supset.eq {1}$ has abelian quotients $C_2$, $C_3$, $V_4$,
  so (c) applies. For $A_5$, the $3$-cycles $(1 2 3)$ and $(2 3 4)$ do not commute (one order sends $1 |-> 2$ while the other sends $1 |-> 3$), so $[A_5, A_5]$ is a nontrivial normal subgroup of $A_5$; simplicity (@ext3A-prop-a5-simple) forces $[A_5, A_5] = A_5$, leaving the derived series constant at $A_5 != {1}$.
]

#definition("Composition series")[
  A *composition series* of a finite group $G$ is a finite chain
  $ G = G_0 > G_1 > dots > G_n = {1}. $
  Each $G_(i + 1)$ is normal in $G_i$, and each quotient $G_i slash G_(i + 1)$ is *simple*, meaning nontrivial with no nontrivial proper normal subgroup.
] <ext3A-def-composition-series>

#theorem("Jordan-Holder theorem")[
  Every finite group has a composition series. If $G$ has two composition series, their simple factors have the same length and, after reordering, are pairwise isomorphic.
] <ext3A-thm-jordan-holder>

#proof-sketch[
  Existence is induction on $|G|$. If $G$ is nontrivial, choose a maximal proper normal subgroup $N$; it exists because $G$ is finite. Maximality makes $G slash N$ simple. By induction, refine $N$ down to the identity with simple factors and place $G$ at the top.

  For uniqueness, the Schreier refinement theorem says that two finite subnormal series admit refinements whose factors match up to isomorphism and order. The Zassenhaus butterfly idea is to compare a term from each chain by taking their intersections and products; the corresponding quotient factors are isomorphic by the second isomorphism theorem. Applying this comparison successively across the two chains and inducting on their lengths produces the refinements. The full indexing argument is omitted here. A composition series cannot acquire a nontrivial refinement: each of its factors is simple, so no proper intermediate normal subgroup can split a factor. The factors in the refinements are therefore the original simple factors, proving that their lists agree up to permutation and isomorphism.
]

The chain $S_5 > A_5 > {1}$ is a composition series: $A_5$ is simple by @ext3A-prop-a5-simple and $S_5 slash A_5$ has order $2$. Thus $A_5$ is a composition factor in @ext3B-prop-quintic. This is the invariant behind the quintic obstruction: a solvable finite group has only cyclic groups of prime order as composition factors, whereas $A_5$ is nonabelian simple; Jordan-Holder makes the mismatch independent of which composition series is chosen.

== Radicals and Geometric Constructions <ext3B-sec-radicals>

#definition("Radical extension, solvable by radicals")[
  An extension $L slash K$ is *radical* if there is a tower
  $K = K_0 subset.eq K_1 subset.eq dots subset.eq K_m = L$ with
  $K_(i + 1) = K_i (alpha_i)$ and $alpha_i^(n_i) in K_i$ for some $n_i >= 1$. A polynomial
  $f in K[x]$ is *solvable by radicals* if its splitting field is contained in a radical
  extension of $K$.
] <ext3B-def-radical>

#theorem("Solvability by radicals forces a solvable group")[
  Let $K$ be a field of characteristic $0$, let $f in K[x]$ and let $L$ be its splitting
  field over $K$. If $f$ is solvable by radicals, then $"Gal"(L slash K)$ is solvable.
] <ext3B-thm-radicals-solvable>

#proof-sketch[
  Let $K subset.eq L subset.eq E$ with $E slash K$ radical, and let $E'$ be the
  Galois closure of $E$ over $K$. Write $N$ for a common multiple of the radical
  exponents $n_i$ (take $N = 1$ if the tower is empty), and let $mu_N$ be the set of
  $N$-th roots of unity. Then $M = E'(mu_N)$ is Galois over $K$, and $K(mu_N) slash K$
  is Galois abelian, since its Galois group embeds in the automorphism group of the cyclic group $mu_N$.
  Starting with $K(mu_N)$, adjoin the $K$-conjugates of each $alpha_i$ one at a time,
  in tower order. Every such conjugate $sigma(alpha_i)$ has $n_i$-th power
  $sigma(alpha_i^(n_i))$ in the current field, which already contains the conjugates of
  $K_i$. With all $n_i$-th roots of unity present, each nontrivial step is a splitting
  field extension whose Galois group embeds in the cyclic group of $n_i$-th roots of unity.
  The tower reaches $M$ because the conjugates generate $E'$. Galois correspondence
  now gives a subnormal series of $"Gal"(M slash K)$ with abelian factors, so the group
  is solvable by @ext3A-prop-solvable. Its restriction quotient $"Gal"(L slash K)$ is
  also solvable because $L slash K$ is Galois.
] <ext3B-thm-radicals-solvable-proof>

The contrapositive is the classical theorem. @ext3A-prop-a5-simple proves that $A_5$ is
simple and nonabelian, hence not solvable by @ext3A-prop-solvable; a quintic whose Galois
group is $S_5$ or $A_5$ therefore has no solution by radicals.

#proposition("A quintic that is not solvable by radicals")[
  The polynomial $x^5 - 4 x + 2$ is irreducible over $QQ$ and its Galois group over $QQ$ is
  $S_5$; consequently it is not solvable by radicals.
] <ext3B-prop-quintic>

#proof-sketch[
  Irreducibility is Eisenstein's criterion at $2$: the leading coefficient is $1$, the
  coefficients of $x^4, x^3, x^2$ are $0$, and $2$ divides the constant coefficient exactly
  once. So the Galois group acts transitively on the five roots, hence contains a $5$-cycle.
  A derivative check shows that the polynomial has exactly three real roots and one pair of
  complex conjugate roots, so complex conjugation acts as a transposition. A transitive
  subgroup of $S_5$ containing a transposition and a $5$-cycle is all of $S_5$. That $S_5$
  is not solvable follows from @ext3A-prop-solvable applied to its composition factor $A_5$,
  and @ext3B-thm-radicals-solvable forbids a solution by radicals. The missing step is
  verifying that a $5$-cycle and a transposition generate $S_5$: since $5$ is prime,
  replacing the $5$-cycle by a suitable power places the two entries of the transposition
  in adjacent positions, and conjugating the transposition by powers of that $5$-cycle
  produces all adjacent transpositions, which generate $S_5$.
] <ext3B-prop-quintic-proof>

#theorem("Constructible numbers have degree a power of 2")[
  Let $x in RR$ be constructible from the points $0$ and $1$ by straightedge and compass.
  Then $[QQ(x) : QQ]$ is a power of $2$.
] <ext3B-thm-constructible-degree>

#proof[
  A construction is a finite sequence of steps, each producing a point as the intersection of
  two lines, of two circles, or of a line and a circle, whose coefficients lie in the field
  $F$ generated by the coordinates produced so far. Solving the resulting linear or quadratic
  equations shows that each new coordinate lies in an extension of $F$ of degree at most $2$:
  two lines give a linear system, and a line or circle meeting a circle gives the roots of a
  quadratic over $F$. By the tower law (@co3-thm-tower-law), the field generated by all
  coordinates used is an iterated extension of $QQ$ with steps of degree $1$ or $2$, so its
  degree over $QQ$ is a power of $2$; the subfield $QQ(x)$ has degree dividing that power.
]

#corollary("The classical impossibilities")[
  Doubling the cube with straightedge and compass is impossible, and so is trisecting the
  angle of $60 degree$.
] <ext3B-cor-impossible>

#proof[
  Doubling the unit cube requires a segment of length $root(3, 2)$, a root of $x^3 - 2$.
  This polynomial is irreducible over $QQ$ by the rational root test, so
  $[QQ(root(3, 2)) : QQ] = 3$, not a power of $2$; by @ext3B-thm-constructible-degree the
  length is not constructible.

  Trisecting $60 degree$ would give an angle of $20 degree$, hence a constructible number
  $c = cos 20 degree$. From $cos 3 theta = 4 cos^3 theta - 3 cos theta$ and
  $cos 60 degree = 1 slash 2$ we get $8 c^3 - 6 c - 1 = 0$. The rational root test admits
  only
  $
    plus.minus 1, plus.minus 1 slash 2, plus.minus 1 slash 4, plus.minus 1 slash 8,
  $
  none is a root, so $8 x^3 - 6 x - 1$ is irreducible over $QQ$ and
  $[QQ(c) : QQ] = 3$, again not a power of $2$.
]

Constructibility is not limited to the triangle, the square and the hexagon: the regular
pentagon is constructible because $cos 72 degree = (sqrt(5) - 1) slash 4$ satisfies
$4 c^2 + 2 c - 1 = 0$ and has degree $2$ over $QQ$. The general criterion, due to Gauss and
Wantzel, is that the regular $n$-gon is constructible exactly when
$n = 2^a p_1 dots p_r$ with the $p_i$ distinct Fermat primes.


== Exercises <ext3A-sec-exercises>

#exercise("Groups of order twice a prime")[
  Let $p$ be an odd prime and $|G| = 2 p$. (a) Show that $G$ has a normal subgroup of
  order $p$, and that $G$ is either cyclic or isomorphic to the dihedral group of order
  $2 p$. (b) Deduce that no group of order $2 p$ is simple. (c) Carry out the argument
  for $p = 5$ explicitly, listing the elements and the structure of the two groups.
] <ext3A-exer-order-2p>

#exercise("The class equation in the symmetric group on four letters")[
  (a) Compute the conjugacy classes of $S_4$ by cycle type and check the class equation
  $
    24 = abs(Z(S_4)) + sum_i [S_4 : C_(S_4) (x_i)].
  $
  (b) Compute the same for $A_4$ and
  explain why the class of a $3$-cycle in $S_4$ splits in $A_4$. (c) Use the class
  equation to show that a group of order $24$ with trivial center is not the direct
  product of two proper subgroups.
] <ext3A-exer-s4-classes>

#exercise("No simple group of order 30")[
  Let $|G| = 30$. (a) Show that $n_5 in {1, 6}$ and $n_3 in {1, 10}$, and rule out
  $n_5 = 6$ and $n_3 = 10$ simultaneously by counting elements of orders $5$ and $3$.
  If $n_5 = 6$, use the action of a Sylow $5$-subgroup on the normal Sylow $3$-subgroup
  to contradict the resulting order of the Sylow $5$-normalizer. Conclude that $n_5 = 1$.
  (b) Show that $G$ has a normal subgroup of order $15$, hence is not simple.
  (c) Identify the four groups of order $30$ up to isomorphism and determine which
  Sylow subgroups are normal in each of the four.
] <ext3A-exer-order-30>

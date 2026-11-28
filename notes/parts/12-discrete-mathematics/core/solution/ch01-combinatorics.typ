#import "/notes/common/template.typ": appendix-section, solution
#import "/notes/common/references.typ": part-ref

#appendix-section([Chapter 1 --- Combinatorics])

#solution(<dm-c-exer-foundational>)[
  Write $|A| = 6$ and $|B| = 4$. *(a)* A function $A -> B$ is determined by
  choosing, for each of the $6$ elements of $A$, one of the $4$ images; the choices
  are independent, so the product rule gives $4^6 = 4096$.

  *(b)* An injection $A -> B$ would exhibit $6$ distinct elements of $B$, so
  $|A| <= |B|$ by the pigeonhole principle; since $6 > 4$ there are none.

  *(c)* An injection $B -> A$ is an ordered list of $4$ distinct elements of $A$,
  namely the images of the four elements of $B$; choosing the list entry by entry
  gives $(6)_4 = 6 dot 5 dot 4 dot 3 = 360$.

  *(d)* A $2$-subset is a choice of two elements with the order of choosing
  forgotten, so the product rule counts $6 dot 5$ ordered pairs and the division
  rule gives $6 dot 5 slash 2! = 15$; for three elements the $6 dot 5 dot 4$ ordered
  lists fall into groups of $3! = 6$, so there are $20$.

  *(e)* The complement $S mapsto A without S$ sends a $2$-subset to a $4$-subset
  and is its own inverse, hence a bijection, so $binom(6, 2) = binom(6, 4)$: this is
  the symmetry of @dm-c-lem-binom-sym at $n = 6$.
]

#solution(<dm-c-exer-calculate>)[
  *(a)* The recurrence $d_n = n d_(n-1) + (-1)^n$ with $d_1 = 0$ and $d_2 = 1$
  gives
  $
    d_3 &= 3 dot 1 - 1 = 2 \
    d_4 &= 4 dot 2 + 1 = 9 \
    d_5 &= 5 dot 9 - 1 = 44 \
    d_6 &= 6 dot 44 + 1 = 265 \
    d_7 &= 7 dot 265 - 1 = 1854.
  $
  The alternating-sum
  formula of @dm-c-thm-derangements gives the same values.

  *(b)* Rotation by $j$ steps has $"gcd"(6, j)$ cycles on the six vertices, each of
  length $6 slash "gcd"(6, j)$: the identity has type $1^6$, rotations by $1$ and $5$
  have one $6$-cycle, rotations by $2$ and $4$ have two $3$-cycles, and the half turn
  has three $2$-cycles. A coloring is fixed exactly when it is constant on each
  cycle, so the six fixed counts are $q^6, q, q^2, q^3, q^2, q$, which at $q = 3$
  are $729, 3, 9, 27, 9, 3$. Burnside's lemma (@dm-c-thm-burnside) averages them:
  $(729 + 3 + 9 + 27 + 9 + 3) slash 6 = 780 slash 6 = 130$ necklaces.
]

#solution(<dm-c-exer-double-count>)[
  *(a)* Let $P = {(S, x) | x in S subset.eq [n]}$. Counting by the size of $S$, a
  $k$-subset contributes $k$ pairs, so
  $
    |P| = sum_(k=0)^n k binom(n, k).
  $
    Counting
  by $x$, each element lies in $2^(n-1)$ subsets, the other $n - 1$ elements being
  arbitrary, so $|P| = n 2^(n-1)$; the two counts agree.

  *(b)* Fix $a in A$ and put $f (S) = S triangle {a}$. A set with $k$ elements is
  sent to a set with $k + 1$ or $k - 1$ elements, so $f$ pairs even subsets with odd
  ones, and $f$ is an involution because ${a} triangle {a} = emptyset$. Hence $f$ is
  a bijection between the even and the odd subsets, each class has $2^(n-1)$ members,
  and the alternating sum, which is the size of the even class minus the size of the
  odd one, is $2^(n-1) - 2^(n-1) = 0$.

  Part (a) is a double count: one set $P$, computed along two partitions. Part (b)
  is a bijective proof: the involution $f$ witnesses that the two class sizes are
  equal, and only the final subtraction is algebraic.
]

#solution(<dm-c-exer-cross-part>)[
  *(a)* The orbit of $x$ is ${g x g^(-1) | g in G}$, exactly the conjugacy class of
  $x$, and $g$ fixes $x$ precisely when $g x = x g$, that is when
  $x in C_G (g)$. Burnside's lemma (@dm-c-thm-burnside) applied to this action gives
  $ |G slash G| = 1 slash |G| sum_(g in G) |C_G (g)| , $
  with the number of conjugacy classes on the left. Conjugacy and centralizers are
  covered in #part-ref(<co3-sec-actions>, [Part IV Core, Chapter 1, Algebraic Structures and Homomorphisms])\; for the conjugation action, the orbit count
  follows from #part-ref(<co3-thm-orbit-stabilizer>, [Part IV Core, Chapter 1, orbit--stabilizer theorem]).

  *(b)* The five cycle types of $S_4$, with the number of elements of each type and
  the order of the centralizer, are: $1^4$: $1$ element and order $24$; the
  transpositions $2 1^2$: $6$ elements and order $4$; the $3$-cycles $3 1$: $8$
  elements and order $3$; the $4$-cycles: $6$ elements and order $4$; the double
  transpositions $2^2$: $3$ elements and order $8$. Each order is $24$ divided by
  the class size, as required by #part-ref(<co3-thm-orbit-stabilizer>, [Part IV Core, Chapter 1, orbit--stabilizer theorem]), and the average is
  $(24 + 24 + 24 + 24 + 24) slash 24 = 120 slash 24 = 5$, the number of cycle types,
  which is the number of conjugacy classes of $S_4$.
]

#solution(<dm-c-exer-further>)[
  *(a)* Let
  $
    A (x) = sum_(n >= 0) a_n x^n.
  $
    Summing the recurrence for $n >= 1$
  gives $A - 1 = 3 x A + 2 x slash (1 - 2 x)$, so
  $
    A (x)
    &= 1 slash ((1 - 2 x) (1 - 3 x)) \
    &= -2 slash (1 - 2 x) + 3 slash (1 - 3 x) .
  $
  Therefore $a_n = 3 dot 3^n - 2 dot 2^n$. It gives $a_1 = 5 = 3 dot 1 + 2$
  and $a_2 = 19 = 3 dot 5 + 4$.

  *(b)* The rotation types on the six faces are $1^6$ once; $1^2 4$ six times
  (quarter turns about face axes); $1^2 2^2$ three times (half turns about face
  axes); $3^2$ eight times (third turns about body diagonals); and $2^3$ six times
  (half turns about edge axes). These account for $1 + 6 + 3 + 8 + 6 = 24$
  rotations and give the stated cycle index. Substituting $t_i = q$ gives
  $
    (q^6 + 6 q^3 + 3 q^4 + 8 q^2 + 6 q^3) slash 24
    &= (q^6 + 3 q^4 + 12 q^3 + 8 q^2) slash 24.
  $
  For $q = 2$, this is
  $
    (64 + 48 + 96 + 32) slash 24
    &= 10.
  $
  A square rotation has order dividing $4$, so its cycles on the vertices have
  lengths only $1$, $2$, or $4$; hence no
  $t_3^2$ term occurs in its cycle index.
]
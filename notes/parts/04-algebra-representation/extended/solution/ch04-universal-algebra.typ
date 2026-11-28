#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Extended Note 4 --- Universal Algebra])

#solution(<ext3G-exer-unary>)[
  A subuniverse is a forward-invariant subset for $s$. Starting at $0$ forces $1$ and then
  $2$; starting at $1$ forces $2$; and starting at $2$ adds nothing. Thus the subuniverses are
  $emptyset$, ${2}$, ${1,2}$ and ${0,1,2}$. The empty set is a subuniverse because there is no
  constant, but it is not a subalgebra. The three nonempty sets listed are all the subalgebras.

  The five equivalence relations are equality, the universal relation, and the three partitions
  ${0,1}|{2}$, ${0}|{1,2}$, ${0,2}|{1}$. Equality and the universal relation are congruences.
  For ${0}|{1,2}$, the only nontrivial related pair is $1 tilde 2$, and its images are both $2$;
  hence this is a congruence. For ${0,1}|{2}$, the related pair $0 tilde 1$ has images $1$ and
  $2$, which are not related. For ${0,2}|{1}$, $0 tilde 2$ has images $1$ and $2$, again not
  related. These last two fail compatibility.

  For equality the quotient is the original chain with $s(0)=1$, $s(1)=2$, $s(2)=2$. For the
  universal relation it is a singleton with its unique unary operation. For the remaining
  congruence its classes are $[0]$ and $[1,2]$, and both classes map to $[1,2]$ under the
  quotient operation.
]

#solution(<ext3G-exer-free>)[
  A word is a finite sequence of letters of $X$. Given a monoid $M$ and a map $f:X -> M$, send
  $x_1 dots x_n$ to $f(x_1) dots f(x_n)$ and the empty word to $1_M$. Concatenation is preserved,
  and every homomorphism extending $f$ must have these values, so the word monoid has the required
  universal property. For $X={x}$ the words are $x^n$ for $n in NN$, and concatenation adds
  exponents; the map $x^n |-> n$ is an isomorphism with $(NN,+,0)$.

  Under the stated assignment, the term evaluates to the word *abbabaab*. There is no
  cancellation in a free monoid.

  For the variety of semilattices, let $F$ be the set of nonempty finite subsets of $X$ with
  binary operation union ($union$) and insertion $eta : X -> F$, $eta(x) = {x}$. Union of
  nonempty finite sets is nonempty, finite, associative, commutative, and idempotent
  ($U union U = U$), so $(F, union)$ is a semilattice. Moreover every $U = {x_1, dots, x_m} in F$
  ($m >= 1$) decomposes as $U = union.big_(i=1)^m eta(x_i)$, so $eta(X)$ generates $F$. Given any
  semilattice $(S, dot)$ (written with join $a or b := a dot b$) and any map $f : X -> S$, define
  $overline(f) : F -> S$ by
  $ overline(f)(U) = or.big_(x in U) f(x). $
  Because $S$ is associative and commutative, the finite join is independent of how the elements
  of $U$ are ordered, and idempotence ($s or s = s$) ensures that repeating an element leaves the
  value unchanged, so $overline(f)$ is well defined. On singletons $overline(f)(eta(x)) = f(x)$,
  and for $U, V in F$, associativity, commutativity, and idempotence on $U inter V$ yield
  $overline(f)(U union V) = (or.big_(x in U) f(x)) or (or.big_(y in V) f(y)) = overline(f)(U) or overline(f)(V)$,
  so $overline(f)$ is a semilattice homomorphism extending $f$. Any homomorphism $h : F -> S$ with
  $h compose eta = f$ must satisfy
  $h(U) = h(union.big_(i=1)^m eta(x_i)) = or.big_(i=1)^m h(eta(x_i)) = or.big_(i=1)^m f(x_i) = overline(f)(U)$,
  proving uniqueness. Hence $(F, union)$ is the free semilattice on $X$. For $X = {a, b}$, its
  elements are ${a}$, ${b}$, and ${a, b}$ (size $2^2 - 1 = 3$), and in general there are
  $2^n - 1$ nonempty subsets of an $n$-element set.
]

#solution(<ext3G-exer-signature>)[
  On $(ZZ,+)$, $f(n)=-n$ is bijective and
  $f(m+n)=-(m+n)=(-m)+(-n)=f(m)+f(n)$, so it is a group automorphism. For multiplication it fails:
  $f(1 dot 1)=-1$, whereas $f(1) dot f(1)=(-1)(-1)=1$. It is not a homomorphism for the
  ring signature, which includes both addition and multiplication. There is no contradiction:
  the theorem about bijective homomorphisms requires preservation of *every* operation in the
  fixed signature, and this map does not preserve multiplication.

  For a concrete two-unary-operation example, take carrier ${0,1}$ and signature $(p,q)$. In
  algebra $A$ let $p^A$ be the identity and $q^A$ the constant-zero map; in algebra $B$ let
  $p^B$ be the identity and $q^B$ the constant-one map. The identity function $A -> B$ preserves
  $p$ but not $q$, since it sends $q^A (0)=0$ to $0$ while $q^B (0)=1$. Thus it is not a
  homomorphism of these algebras, despite being a bijection of their carriers.
]

#solution(<ext3G-exer-modules>)[
  Let $N$ be a submodule of $M$. The relation $a tilde_N b$ means $a-b in N$. It is an equivalence
  relation because $0 in N$, $N$ is closed under additive inverses, and it is closed under addition.
  If $a_i-b_i in N$ for a module operation, additivity and scalar closure show that the outputs
  differ by an element of $N$. The zero constant is related to itself, so this is a congruence.

  Conversely, let $theta$ be a congruence and put $N={m in M : m theta 0}$. Compatibility with
  addition and negation makes $N$ an additive subgroup; compatibility with each scalar operation
  makes it a submodule. If $a theta b$, compatibility gives $a-b theta 0$, so $a-b in N$. If
  $a-b in N$, then $a-b theta 0$; adding $b$ to both sides gives $a theta b$. Therefore
  $theta=tilde_N$. The quotient algebras have the same classes and operations, so the identity
  $[a]_theta |-> a+N$ is an isomorphism $M/theta tilde.equiv M/N$. This is precisely the module
  first isomorphism theorem #part-ref(<co3-thm-first-iso-modules>, [the first isomorphism theorem for modules]) from Part IV: the kernel of a module
  homomorphism is a submodule, and its image is isomorphic to the quotient by that kernel.
]
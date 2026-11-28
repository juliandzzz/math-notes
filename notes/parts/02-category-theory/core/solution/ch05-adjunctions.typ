#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 5 --- Adjunctions])

#solution(<co2-exer-free-bijection>)[
  Identify $op("Free") X$ with $(NN, +)$ by $[a]^n |-> n$; a function
  $f : X -> U M$ is then just an element $k := f(a) in NN$, and a monoid
  homomorphism $NN -> NN$ is multiplication by some $c$, written $phi_c$.

  *(a)* For $f$ with $f(a) = k$ we have $Phi(f)(n) = k n$, and
  $Psi(phi_c)(a) = phi_c (1) = c$. Hence
  $Psi(Phi(f))(a) = Phi(f)(1) = k = f(a)$ and
  $Phi(Psi(phi_c))(n) = c n = phi_c (n)$, so both composites are identities. On
  the two requested homomorphisms: for $phi_2$ the transpose is $a |-> 2$, and
  $Phi$ of that function is $n |-> 2 n$; for $phi_0$ the transpose is $a |-> 0$
  and $Phi$ of it is $n |-> 0$.

  *(b)* Every word is a concatenation of singleton words,
  $x_1 dots.c x_n = [x_1] dots.c [x_n]$, and a monoid homomorphism preserves
  concatenation, so $phi(x_1 dots.c x_n) = phi([x_1]) dots.c phi([x_n])$ depends
  only on the values of $phi$ on the generators. This is exactly the injectivity
  of $Psi$: $Psi(phi) = Psi(phi')$ forces agreement on generators, hence $phi = phi'$.

  *(c)* Nonempty words under concatenation lack an identity: concatenating a
  nonempty word increases length, so it cannot act as a unit. Interpreted as
  semigroup maps into the underlying semigroup of $M$, neither map is lost.
  In fact, restricting to nonempty words gives a bijection, since any such
  semigroup map extends uniquely by sending the empty word to $1_M$. For
  $(NN, +)$ this assigns $0$ to the empty word, including for $phi_0$.
]

#solution(<co2-exer-triangle>)[
  Write $eta_X (x) = [x]$ and let $epsilon_M$ evaluate a word by multiplying its
  letters.

  *(a)* Let $m in U M$. Then $eta_(U M)(m) = [m]$ is a one-letter word, and
  $U epsilon_M$ evaluates it as the single product $m$; hence
  $ U epsilon_M compose eta_(U M) = 1_(U M) . $

  *(b)* Let $w = x_1 dots.c x_n in op("Free") X$. Then $op("Free") eta_X$ maps
  $w$ to the word of singletons $[x_1] dots.c [x_n]$ in
  $op("Free")(U (op("Free") X))$, and $epsilon_(op("Free") X)$ evaluates it by
  concatenating the entries, which returns $x_1 dots.c x_n = w$; for $n = 0$ the
  empty word goes to the empty word, whose value is the identity. So
  $ epsilon_(op("Free") X) compose op("Free") eta_X = 1 . $

  Before testing any candidate counit $tilde(epsilon)_M$ against the triangle identities,
  one must check that each component $tilde(epsilon)_M : op("Free")(U M) -> M$ is actually a
  morphism in $op("Mon")$ (and natural in $M$). For instance, the reversed-product map
  $m_1 dots.c m_n |-> m_n dots.c m_1$ agrees with $epsilon_M$ on one-letter words $[m]$, so
  as a function of sets it satisfies $U tilde(epsilon)_M compose eta_(U M) = 1_(U M)$, yet once $M$
  is non-commutative ($a b != b a$) it is *not* a monoid homomorphism: sending $[a]$ to $a$
  and $[b]$ to $b$ forces a homomorphism to map $[a][b]$ to $a b$, whereas the reversed rule
  sends it to $b a$. Indeed, by @co2-exer-free-bijection (b)--(c), a monoid homomorphism out of
  $op("Free")(U M)$ is uniquely determined by its values on length-one words $[m]$ (and
  empty word $epsilon$), so no actual monoid homomorphism can satisfy the right triangle while
  disagreeing with $epsilon_M$ on words of length $>= 2$. Thus words of length $0$ and length
  $>= 2$ detect a mistyped set formula (such as dropping the empty word, projecting to one
  letter, or reversing multiplication) via failure of the homomorphism laws or of the left
  triangle. For a legitimate pair of natural transformations in the ambient category that
  genuinely satisfies the right triangle while failing the left, see @co2-ex-one-triangle-fails
  in Chapter 5.
]

#solution(<co2-exer-universal-adjoint>)[
  Let $(F_0 A, eta_A)$ denote the chosen universal arrow from $A$ to $G$.

  *(a)* For $f : A' -> A$ the composite $eta_A compose f : A' -> G F_0 A$ is a
  morphism into $G$ from $A'$, so universality of $(F_0 A', eta_(A'))$ yields
  a unique $F f : F_0 A' -> F_0 A$ with
  $G (F f) compose eta_(A') = eta_A compose f$. For the identities: $1_(F_0 A)$
  satisfies $G (1_(F_0 A)) compose eta_A = eta_A$, so uniqueness gives
  $F (1_A) = 1_(F_0 A)$. For $A'' --f--> A' --g--> A$, both $F (g compose f)$ and
  $F g compose F f$ send $eta_(A'')$ to
  $G (F g) compose G (F f) compose eta_(A'') = G (F g) compose eta_(A') compose f
  = eta_A compose g compose f$, so uniqueness gives
  $ F (g compose f) = F g compose F f . $

  *(b)* For $B in D$ apply universality of $(F_0 G B, eta_(G B))$ to
  $1_(G B) : G B -> G B$: there is a unique $epsilon_B : F_0 G B -> B$ with
  $G epsilon_B compose eta_(G B) = 1_(G B)$, which is the right triangle. For the
  left triangle, $epsilon_(F A) compose F eta_A$ and $1_(F A)$ are both morphisms
  $F A -> F A$, so by uniqueness in the universal property of $(F A, eta_A)$ it
  suffices that they agree after applying $G$ and composing with $eta_A$; both
  give $eta_A$, using the definition of $epsilon$ at $B := F A$ and naturality of
  $eta$ at $eta_A$. For naturality of $epsilon$, let $g : B -> B'$; both
  $epsilon_(B') compose F G g$ and $g compose epsilon_B$ are morphisms
  $F G B -> B'$ which, after applying $G$ and composing with $eta_(G B)$, equal
  $G g$, so uniqueness at $(F_0 G B, eta_(G B))$ makes them equal.

  *(c)* With $eta$ natural and both triangles verified, the hypotheses of
  @co2-thm-unitcounit-to-hom hold for $(F, G, eta, epsilon)$, and the theorem
  produces the natural bijection $D(F A, B) tilde.eq C(A, G B)$. Hence
  $ F tack.l G . $
]

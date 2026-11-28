#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 3 --- Universal Properties and Yoneda])

#solution(<co2-exer-monoid-representable>)[
  Write $NN = (NN, +, 0)$ for the additive monoid of natural numbers.

  (a) Define $Phi_M : op("Mon")(NN, M) -> U(M)$ by $Phi_M (phi) = phi(1)$. It has an
  inverse: given $m in U(M)$, set $psi_m (n) = m^n$, where $m^0 = e$ and
  $m^(n+1) = m^n dot m$. Then $psi_m$ is a monoid homomorphism, because
  $psi_m (0) = e$ and $psi_m (n + k) = m^(n+k) = m^n dot m^k$; and $Phi_M (psi_m) = m$.
  Conversely, for a homomorphism $phi$ and any $n$, additivity gives:

  $
    phi(n) &= phi(1 + dots + 1) \
    &= phi(1)^n \
    &= psi_(phi(1))(n)
  $

  so $psi_(Phi_M (phi)) = phi$.
  Hence $Phi_M$ is a bijection.

  (b) Let $h : M -> N$ be a monoid homomorphism. The square to check is
  $U(h) compose Phi_M = Phi_N compose op("Mon")(NN, h)$. On the left,
  $U(h)(Phi_M (phi)) = h(phi(1))$; on the right, $op("Mon")(NN, h)(phi) = h compose phi$,
  so $Phi_N (h compose phi) = (h compose phi)(1) = h(phi(1))$. The two sides agree for
  every $phi$, and this is the naturality of $Phi$ in the argument $M$.

  (c) The universal element is $1 in U(NN)$, i.e. the pair $(NN, 1)$. It is universal in the
  sense of @co2-def-universal-element: for $m in U(M)$ there is a unique homomorphism
  $NN -> M$ carrying $1$ to $m$, namely $psi_m$. This is the same statement as (a) read at
  the level of elements, and it exhibits $NN$ as the free monoid on one generator.
]

#solution(<co2-exer-yoneda-inverse>)[
  Throughout, $alpha^x$ denotes the candidate transformation
  $alpha^x_B (f) = F(f)(x)$ for $f : A -> B$, and $Phi_A$, $Psi_A$ are the maps of
  @co2-thm-yoneda-lemma.

  (a) Take $F = "Hom"(A, -)$ and $x = 1_A in F(A) = C(A, A)$. Then
  $alpha^x_B (f) = F(f)(1_A) = f compose 1_A = f$, so $alpha^x_B$ is the identity function
  on $C(A, B)$ for every $B$. Hence $alpha^(1_A)$ is the identity natural transformation of
  $"Hom"(A, -)$, as it must be: the element $1_A$ is the element that the identity
  transformation corresponds to.

  (b) Let $x in F(A)$ be arbitrary and let $h : B -> B'$. Naturality requires
  $F(h)(alpha^x_B (f)) = alpha^x_(B')(h compose f)$ for every $f : A -> B$.
  Computing:

  $
    F(h)(alpha^x_B (f)) &= F(h)(F(f)(x)) \
    &= F(h compose f)(x),
  $

  using $F(h compose f) = F(h) compose F(f)$, and
  $alpha^x_(B')(h compose f) = F(h compose f)(x)$ by definition.
  The two sides are equal term by term, so $alpha^x$ is natural without any additional hypothesis on
  $x$ or on $F$.

  (c) The first composite is the identity:

  $
    Phi_A (alpha^x) &= alpha^x_A (1_A) \
    &= F(1_A)(x) \
    &= x.
  $

  A functor preserves identities. For the other composite, take $alpha$ and $f : A -> B$;
  naturality of $alpha$ at $f$ gives

  $
    F(f)(alpha_A (1_A)) &= alpha_B (f compose 1_A) \
    &= alpha_B (f)
  $

  so
  $alpha^(alpha_A (1_A))$ and $alpha$ have the same component at every $B$, i.e. $Psi_A (Phi_A (alpha)) = alpha$.
]

#solution(<co2-exer-uniqueness-yoneda>)[
  Let $F : C^op -> op("Set")$ with representations $rho : "Hom"(-, A) tilde.eq F$ and
  $rho' : "Hom"(-, A') tilde.eq F$, and define
  $ sigma = (rho')^(-1) compose rho : "Hom"(-, A) tilde.eq "Hom"(-, A'). $

  (a) Set $f = sigma_A (1_A) : A -> A'$ and $g = sigma_(A')^(-1)(1_(A')) : A' -> A$. The
  naturality square of $sigma$ at the morphism $g : A' -> A$ is
  $sigma_(A')(C(g, A)(1_A)) = C(g, A')(sigma_A (1_A))$. The left side is
  $sigma_(A')(1_A compose g) = sigma_(A')(g) = 1_(A')$, and the right side is $f compose g$;
  so $f compose g = 1_(A')$. The naturality square of $sigma^(-1)$ at the morphism
  $f : A -> A'$ is

  $
    sigma_(A')^(-1)(C(f, A')(1_(A'))) = C(f, A)(sigma_(A')^(-1)(1_(A')))
  $

  The left side evaluates as

  $
    sigma_(A')^(-1)(1_(A') compose f) &= sigma_(A')^(-1)(f) \
    &= 1_A,
  $

  and the right side is $g compose f$; so $g compose f = 1_A$. Hence $f$ is an isomorphism with
  inverse $g$.

  (b) If $psi : A -> A'$ satisfies $rho' compose "Hom"(-, psi) = rho$, then
  $"Hom"(-, psi) = (rho')^(-1) compose rho = sigma$. The component of this equality at $A$,
  evaluated at $1_A$, gives $psi = sigma_A (1_A) = f$. So $f$ is the only such
  isomorphism: the isomorphism is determined by the pair of representations.

  (c) The argument takes both representations as given and compares them; it produces the
  isomorphism between the two representing objects, not an object representing $F$. The
  statement that a representing object exists is the hypothesis of representability, and
  establishing it requires a construction or an independent existence theorem. What the
  argument gives is that the two given representations determine a unique compatible
  isomorphism, which is why the representing object may be referred to as "the" object
  with the property.
]

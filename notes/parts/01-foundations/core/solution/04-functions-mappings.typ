#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 4 --- Functions and Mappings])

#solution(<co4-exer-image-preimage>)[
  For the union identity, let $a in A$. Then
  $
    a in f^(-1)[T union U]
    &<=> f(a) in T union U \
    &<=> f(a) in T or f(a) in U.
  $
  The last condition is equivalent to $a in f^(-1)[T] union f^(-1)[U]$, which proves equality by set extensionality. Replacing "or" by "and" gives
  $
    a in f^(-1)[T inter U]
    &<=> f(a) in T and f(a) in U \
    &<=> a in f^(-1)[T] inter f^(-1)[U],
  $
  and hence the intersection identity.

  For strictness of the image inclusion, let $A$ have two distinct elements $x,y$, let $B$ have one element $b$, and let $f$ be the constant map to $b$. Take $S$ to contain $x$ alone and $R$ to contain $y$ alone. Then $S inter R$ is empty, so its image is empty, while both $f[S]$ and $f[R]$ contain $b$. Thus their intersection is nonempty.
]

#solution(<co4-exer-composition-cancellation>)[
  If $f(a_1)=f(a_2)$, applying $g$ gives $(g compose f)(a_1)=(g compose f)(a_2)$. Injectivity of $g compose f$ yields $a_1=a_2$, so $f$ is injective. If $h compose g$ is surjective, for every $d in D$ there exists $b in B$ with $h(g(b))=d$. Thus $g(b) in C$ is a preimage of $d$ under $h$, so $h$ is surjective.

  The first converse fails if $f$ is injective but $g$ identifies two points in its image: take $A$ and $B$ with two elements, let $f$ be a bijection, and let $g:B -> C$ be constant. Then $g compose f$ is not injective. The second converse fails if $h$ is surjective but $g$ does not reach every input to $h$: let $C$ and $D$ each have two elements, let $h:C -> D$ be a bijection, and let $g:B -> C$ be constant. Then $h$ is surjective but $h compose g$ is constant and not onto $D$.
]

#solution(<co4-exer-bijection-complement>)[
  Let $b in B$. If $b in f[A without S]$, then $b=f(a)$ for some $a$ outside $S$. Hence $b in f[A]$ and $b in.not f[S]$: if $b=f(s)$ for some $s in S$, injectivity would force $a=s$, a contradiction. This proves $f[A without S] subset.eq f[A] without f[S]$. Conversely, suppose $b in f[A] without f[S]$. There is $a in A$ with $f(a)=b$. This $a$ cannot lie in $S$, since that would put $b$ in $f[S]$. So $b in f[A without S]$. Thus $f[A without S]=f[A] without f[S]$. Since $f$ is surjective, $f[A]=B$, which gives the claimed formula.

  Surjectivity is needed to replace $f[A]$ by $B$: if $f$ is an injection whose range omits a point of $B$, that omitted point belongs to $B without f[S]$ for every $S$ but never belongs to $f[A without S]$.
]

#solution(<co4-exer-exponential-laws>)[
  Define $Phi(h)=(h_B,h_C)$ for $h:A -> B times C$, where $h_B (a)=b$ and $h_C (a)=c$ whenever $h(a)=(b,c)$. Define $Psi(u,v):A -> B times C$ by $Psi(u,v)(a)=(u(a),v(a))$. Then for every $a in A$,
  $Psi(Phi(h))(a)=(h_B (a),h_C (a))=h(a)$,
  so $Psi compose Phi$ is the identity. For each pair $(u,v)$ and every $a$,
  $Phi(Psi(u,v))=(a mapsto u(a), a mapsto v(a))=(u,v)$,
  so $Phi compose Psi$ is also the identity.

  For currying, define $K_F (a)(b)=F(a,b)$, and conversely define $F_K (a,b)=K(a)(b)$. For all $a,b$,
  $F_(K_F)(a,b)=K_F (a)(b)=F(a,b)$,
  while $K_(F_K)(a)(b)=F_K (a,b)=K(a)(b)$. Extensionality at each function space shows that both composites are identity functions, so the two displayed correspondences are bijections.
]

#solution(<co4-exer-product-universal>)[
  Define $p(x)=(u(x),v(x))$. Then the first and second projections give $pi_1(p(x))=u(x)$ and $pi_2(p(x))=v(x)$ for every $x$. If $q$ satisfies the same equations, then
  $q(x)=(pi_1(q(x)),pi_2(q(x)))=(u(x),v(x))=p(x)$
  for every $x$, so extensionality gives $q=p$. This proves both existence and uniqueness.

  When $X=A$ and $u=v="id"_A$, the constructed function sends $a$ to $(a,a)$, which is exactly $Delta_A$. Finally, for each $s in S$:
  $(f compose iota_S)(s)=f(iota_S (s))=f(s)=(f|_S)(s).$
  The two functions from $S$ to $D$ agree at every input, hence are equal by extensionality.
]

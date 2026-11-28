// Solutions to selected exercises of Chapter 5.

#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 5 --- Homological Algebra and Exactness])

#solution(<co4-u3-exer-foundations>)[
(a) Suppose $f$ is monic and let $k: K -> X$ be a kernel of $f$. Then $f compose k = 0 = f compose 0$, so $k = 0$
  because $f$ is monic. Since $k$ is monic, $k compose op("id")_K = k = 0 = k compose 0$, hence $op("id")_K = 0$;
  an object whose identity morphism is zero is a zero object, because $op("Hom")(K, T)$
  and $op("Hom")(T, K)$ each consist only of the zero morphism for every $T$. Conversely, if $op("ker") f = 0$ and $f compose u = f compose v$ for $u, v: T -> X$,
  then $f compose (u - v) = 0$, so $u - v$ factors through $op("ker") f = 0$, hence $u - v = 0$ and $u = v$. The
  cokernel statement is dual.

(b) The sequence $0 -> X ->^(f) Y$ is exact at $X$ iff $op("im")(0 -> X) = op("ker") f$, and $op("im")(0 -> X) = 0$;
  by (a) this says that $f$ is monic. Similarly $X ->^(f) Y -> 0$ is exact at $Y$ iff $op("im") f = op("ker")(Y -> 0) = Y$,
  that is, iff $f$ is epic.

(c) If $f$ is monic and epic then $op("ker") f = 0$ and $op("coker") f = 0$ by (a), so $op("Coim") f = op("coker")(op("ker") f) = X$
  and $op("im") f = op("ker")(op("coker") f) = Y$; the canonical morphism $op("Coim") f -> op("im") f$, through
  which $f$ factors, is therefore an isomorphism, and so is $f$. In $0 -> A ->^(i) B ->^(p) C -> 0$, exactness
  at $B$ gives $op("im") i = op("ker") p$, and $i$ is monic, so $i$ is a kernel of $p$; dually $p$ is a cokernel
  of $i$.
]

#solution(<co4-u3-exer-tor-gcd>)[
Let $P_bullet$ be the resolution $0 -> ZZ ->^(dot n) ZZ -> ZZ \/ n ZZ -> 0$, with $P_0 = P_1 = ZZ$ and $P_k = 0$
  for $k >= 2$.

(a) Applying $op("Hom")_ZZ (-, ZZ \/ m ZZ)$ to the unaugmented complex $P_bullet$ and using $op("Hom")(ZZ, M) tilde.equiv M$, $u |-> u(1)$, gives
  $ 0 -> ZZ \/ m ZZ ->^(dot n) ZZ \/ m ZZ -> 0. $
  Hence:
  $
    op("Ext")_ZZ^0 &= op("ker")(dot n)\
    &= {x in ZZ \/ m ZZ : n x = 0}\
    &= (m \/ g) ZZ \/ m ZZ\
    &tilde.equiv ZZ \/ g ZZ,\
    op("Ext")_ZZ^1 &= op("coker")(dot n)\
    &= (ZZ \/ m ZZ) \/ (g ZZ \/ m ZZ)\
    &tilde.equiv ZZ \/ g ZZ,
  $
  The higher Ext-groups vanish because $P_k = 0$ for $k >= 2$.

(b) Tensoring the unaugmented complex $P_bullet$ with $ZZ \/ m ZZ$ and using $ZZ times.o ZZ \/ m ZZ tilde.equiv ZZ \/ m ZZ$ gives
  $ 0 -> ZZ \/ m ZZ ->^(dot n) ZZ \/ m ZZ -> 0, $
  so $op("Tor")_1^ZZ = op("ker")(dot n) tilde.equiv ZZ \/ g ZZ$ and $op("Tor")_0^ZZ = op("coker")(dot n) tilde.equiv ZZ \/ g ZZ$;
  again the higher groups vanish.

(c) By Stacks #("\u{00A7}")6, $op("Ext")_ZZ^1 (ZZ \/ n ZZ, ZZ \/ m ZZ)$ classifies extensions $0 -> ZZ \/ m ZZ -> E -> ZZ \/ n ZZ -> 0$ up to *equivalence of extensions*, meaning an isomorphism $E -> E'$ that induces the identity on both ends $ZZ \/ m ZZ$ and $ZZ \/ n ZZ$ (not merely an abstract isomorphism of middle groups). The computation yields $g$ classes, with the split extension $ZZ \/ m ZZ plus.o ZZ \/ n ZZ$ as the zero class. Taking $n = m = 3$ ($g = 3$) shows why fixing the ends matters: the two nonzero classes can share the same middle group $E = ZZ \/ 9 ZZ$ and the same quotient projection $p : ZZ \/ 9 ZZ ->> ZZ \/ 3 ZZ$ ($x mod 9 |-> x mod 3$), with the left generator $1 mod 3$ embedded via $i_1 (1) = 3$ and $i_2 (1) = 6$, respectively. Any endomorphism $phi : ZZ \/ 9 ZZ -> ZZ \/ 9 ZZ$ is multiplication by some $c in ZZ \/ 9 ZZ$; preserving $p$ forces $c equiv 1 mod 3$, whereas $phi (3) = 6$ forces $c equiv 2 mod 3$, so no equivalence of extensions links them even though the middle groups and projections coincide.
  Similarly, the result is:
  $
    op("Tor")_0^ZZ (ZZ \/ n ZZ, ZZ \/ m ZZ) &tilde.equiv ZZ \/ n ZZ times.o ZZ \/ m ZZ\
    &tilde.equiv ZZ \/ g ZZ,
  $
  which is the tensor product computed in (b).
]

#solution(<co4-u3-exer-banach-not-abelian>)[
(a) The zero space is a zero object. For Banach spaces $X, Y$ let $X plus.o Y$ carry the norm $norm((x, y)) = max(norm(x), norm(y))$;
  the inclusions and projections are bounded and satisfy the biproduct identities, so $X plus.o Y$ is a biproduct.
  The set $op("Hom")(X, Y)$ is an abelian group under pointwise addition and composition is bilinear, so
  $op("Ban")$ is additive.

(b) $T$ is bounded with $norm(T) <= 1$ and injective, so $op("ker") T = 0$. Its image contains the finitely
  supported sequences and is therefore dense, so $op("coker") T = ell^1 \/ overline(op("im") T) = 0$. Hence
  $op("Coim") T = ell^1$ and $op("im") T = op("ker")(op("coker") T) = ell^1$, and the canonical morphism
  $op("Coim") T -> op("im") T$ is $x |-> (x_n \/ n)$. It is injective with dense proper range (see (c)); its
  set-theoretic inverse on the actual range is $y |-> (n y_n)$, which is unbounded since $T(n e_n) = e_n$ and
  $norm(n e_n) = n$ while $norm(e_n) = 1$. Thus the canonical morphism is not an isomorphism of Banach spaces.

(c) Since $op("coker") T = 0$, $T$ is an epimorphism. It is also a monomorphism, being injective. It is not surjective: the element $(1 \/ n^2)_n$ lies in
  $ell^1$, but $T x = (1 \/ n^2)_n$ forces $x_n = 1 \/ n$, and $(1 \/ n)_n$ is not in $ell^1$. In an abelian
  category this $T$ would have to be an isomorphism: the coimage of a monomorphism is its source,
  and the categorical image of an epimorphism is its target. The canonical comparison between
  them is an isomorphism in an abelian category, but for $T$ this comparison is $T$ itself.
]

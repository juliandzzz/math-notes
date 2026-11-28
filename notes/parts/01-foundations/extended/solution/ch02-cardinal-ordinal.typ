#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Note 2 --- Cardinals, Ordinals, and Choice])

#solution(<ch10-exer-foundational>)[
  *(a)* Fix $n$. Choose $n$ distinct elements successively from infinite $A$: at each step the previously chosen finite set
  cannot exhaust $A$. Their enumeration defines an injection $[n] -> A$. Conversely, if $A$ has $m$ elements, no injection
  $[m+1] -> A$ exists by the pigeonhole principle.

  *(b)* Let $f:A -> A'$ and $g:B -> B'$ be bijections. Define $h$ on $A union B$ by $f$ on $A$ and $g$ on $B$.
  Disjointness of $A,B$ makes this a function, disjointness of $A',B'$ and injectivity of each piece make it injective,
  and surjectivity of the pieces makes it onto $A' union B'$. Thus $h$ is a bijection.

  *(c)* For finite $F subset.eq NN$, list $NN without F$ in increasing order as $a_0 < a_1 < a_2 < dots$; this list
  exists because the complement of a finite set in $NN$ is infinite. The map $n |-> a_n$ is an increasing bijection
  $NN -> NN without F$. For $F=NN$, the target is empty and no map from the nonempty set $NN$ to it can be a bijection.
]

#solution(<ch10-exer-calculation>)[
  The first three expressions are ordinal operations. Recursion gives
  $ (omega + 1) dot 2 = (omega + 1) + (omega + 1) = omega + (1 + omega) + 1 = omega dot 2 + 1 , $
  while $omega dot 2+1$ is already that successor, and $(omega+1)+omega=omega+(1+omega)=omega dot 2$.
  Here $1+omega=omega$, but $omega+1>omega$, so the first two are distinct from the third.

  The final three are cardinal operations. Assume the well-ordering theorem, as required by the infinite-cardinal absorption
  theorem. Since $frak(c)=2^(aleph_0)>aleph_0$, absorption gives $aleph_0+frak(c)=frak(c)$, $frak(c) dot frak(c)=frak(c)$, and
  $
    2^(aleph_0) dot 2^(aleph_0)
    &= frak(c) dot frak(c) \
    &= frak(c).
  $
  The ordinal value of $(omega+1) dot 2$ and
  $omega dot 2+1$ is $omega dot 2+1$; as cardinal products and sums each of those countable order types has cardinal
  $aleph_0$, while $(omega+1)+omega$ also has cardinal $aleph_0$.
]

#solution(<ch10-exer-cbs>)[
  The sets $D_n$ are pairwise disjoint: $D_0=B without A$, and if $x in D_n$ then $f(x) in A$, so every $D_(n+1)$
  lies in $A$, disjoint from $D_0$; injectivity of $f$ propagates disjointness between levels. The map $h$ is well defined:
  on $C$ it uses $f:B -> A$, and outside $C$ it is the identity into $A$, since $x in.not C$ implies $x in A$.

  For $x in C$, $f(x) in C$ because $x in D_n$ implies $f(x) in D_(n+1)$; for $x in.not C$, $h(x)=x$.
  To check injectivity, two points in $C$ have equal images only if equal by injectivity of $f$; two outside $C$ are fixed;
  and a point $x in C$ cannot share its image with a fixed point $y in.not C$, because $f(x) in C$ whereas $y$ is not.

  For surjectivity take $a in A$. If $a in.not C$, then $h(a)=a$. If $a in C$, it is not in $D_0$, so it lies in
  some $D_(n+1)=f(D_n)$; write $a=f(x)$ with $x in D_n subset.eq C$. Then $h(x)=a$. Thus $h$ is bijective.
]

#solution(<ch10-exer-cross-part>)[
  Put $X_n=K^n times X^n$, coding an ordered list of $n$ coefficients and $n$ vectors. Since $K$ and $X$ are countable,
  each finite product $X_n$ is countable: iterate the pairing bijection from @ch10-lem-pairing, together with injections into
  $NN$. The set of all finite codes $union_(n in NN) X_n$ is countable by @ch10-thm-countable-union, under its stated
  countable-choice hypothesis. The map sending a code to its indicated linear combination is a surjection onto the span of
  $X$, so the span is countable (choose the least code for each vector using the induced enumeration).

  If $X$ spans $V$, this proves $V$ countable. Applying the contrapositive to $RR$ over the countable field $QQ$ shows
  that $RR$ has no countable spanning set. A basis is a spanning set, so its cardinality, the dimension from Part IV's
  module chapter, cannot be countable; hence the dimension is uncountable. Countability of finite sequences is the key
  step: without it, the set of possible linear combinations would not yet be known to be countable.
]
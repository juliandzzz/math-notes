#import "/notes/common/template.typ": definition, theorem, lemma, example, exercise, remark, proof, reference-note

= $C^*$-Algebras, Tensor Powers and Fock-Space Operators <p5-note-operator-methods>

Whereas Chapter 8 and Extended Note 3 analyze single Hilbert-space operators, $C^*$-algebras and von Neumann algebras treat norm-closed and WOT/SOT-closed self-adjoint operator algebras. In this framework, the GNS construction realizes any state on a unital $C^*$-algebra through a cyclic Hilbert-space representation, and the bicommutant theorem characterizes von Neumann algebras algebraically by $cal(A)=cal(A)''$. Completing tensor products and projecting onto their symmetric and antisymmetric powers yields the bosonic and fermionic Fock spaces, where antisymmetry makes the CAR operators bounded while the bosonic CCR operators remain unbounded and require explicit maximal direct-sum domains. Throughout, scalars are $CC$ and inner products are linear in the first variable.

== $C^*$-Algebras and Their Representations <co4-xg-sec-cstar>

#definition([$C^*$-algebra])[
  A star-algebra $cal(A)$ over $CC$ is an associative complex algebra with a conjugate-linear involution $a |-> a^*$ satisfying $(a b)^* = b^* a^*$ and $(a^*)^* = a$. A $C^*$-algebra is a star-algebra that is complete for a norm with $norm(a b) <= norm(a) norm(b)$, $norm(a^*) = norm(a)$ and the $C^*$-identity
  $ norm(a^* a) = norm(a)^2 quad (a in cal(A)). $
  Unless stated otherwise, algebras need not have a unit. A unital $C^*$-algebra has an identity $1$, with $norm(1)=1$ if the algebra is nonzero. The zero algebra is allowed as a unital algebra with $1=0$. A star-homomorphism preserves addition, multiplication, scalar multiplication, and involution; it is *unital* if it sends $1$ to $1$.
] <co4-xg-def-cstar>

The model example is $B(H)$ for a complex Hilbert space $H$, with operator norm and Hilbert-space adjoint. An element of a $C^*$-algebra is _positive_ if it is self-adjoint with spectrum in $[0,infinity)$ (computed in the unitization when the algebra is nonunital), equivalently if it equals $b^*b$ for some $b$ in the algebra. The resulting partial order yields the bound $0 <= c^*c <= norm(c)^2 1$ in a unital algebra (or in the unitization), used to verify boundedness in the GNS construction (@co4-xg-thm-gns).

#definition([Representations on Hilbert space])[
  A *star representation* of a $C^*$-algebra $cal(A)$ on $H$ is a star-homomorphism $pi : cal(A) -> B(H)$. It is *nondegenerate* if the linear span of $pi(cal(A))H$ is dense in $H$. When $cal(A)$ is unital, a representation is nondegenerate exactly when $pi(1)=I_H$; it is then called unital. A representation may have a nonzero kernel and so need not be faithful. Two representations are unitarily equivalent if a unitary $U$ intertwines them: $U pi(a) U^(-1) = rho(a)$ for every $a$.
] <co4-xg-def-representation>

#theorem([Concrete representation theorem])[
  Every abstract $C^*$-algebra is isometrically star-isomorphic to a norm-closed star-subalgebra of $B(H)$ for some Hilbert space $H$. For a unital algebra, the representation can be chosen unital.
] <co4-xg-thm-gn>

#reference-note[
  The Gelfand--Naimark theorem is cited without proof: @co4-xg-thm-gns constructs a cyclic representation from each state, without proving that the direct sum over all states is faithful. Contractivity of star-homomorphisms and isometry of injective star-homomorphisms are likewise cited from the references below.
]

== States and the GNS Construction <co4-xg-sec-gns>

#definition([Positive functionals and states])[
  A linear functional $omega : cal(A) -> CC$ is *positive* if $omega(a^* a) >= 0$ for every $a$. On a unital $C^*$-algebra a *state* is a positive linear functional with $omega(1)=1$. A triple $(pi,H,xi)$ is a *cyclic representation implementing* $omega$ if $pi$ is a unital representation, $norm(xi)=1$, the span of $pi(cal(A))xi$ is dense, and $omega(a)=lr(chevron.l  pi(a)xi,xi  chevron.r)$ for every $a$.
] <co4-xg-def-state>

#lemma([Cauchy--Schwarz for a positive functional])[
  If $cal(A)$ is a unital $C^*$-algebra and $omega$ is positive, then
  $ abs(omega(b^* a))^2 <= omega(a^* a) omega(b^* b) quad (a,b in cal(A)). $
] <co4-xg-lem-cs>

#proof[
  Unlike Core's positive-definite Cauchy--Schwarz inequality (@co4-u4-lem-cs), the GNS construction needs the inequality for the positive semidefinite form $lr(chevron.l  a,b  chevron.r)_omega := omega(b^* a)$ before $N={a:omega(a^*a)=0}$ can be shown to be a subspace and quotiented out. Positivity and square roots make $omega$ real and nonnegative on positive elements. For self-adjoint $h$, both $norm(h)1+h$ and $norm(h)1-h$ are positive, so $omega(h)$ is real; writing any $x$ as a linear combination of self-adjoint elements gives $omega(x^*)=overline(omega(x))$. Therefore $lr(chevron.l  a,b  chevron.r)_omega := omega(b^* a)$ is sesquilinear, linear in its first variable, and nonnegative on the diagonal. Positivity of $omega((a + z b)^*(a + z b))$ for every $z in CC$ implies the usual quadratic-discriminant inequality when $omega(b^*b)>0$. If $omega(b^*b)=0$, positivity for every scalar $z$ forces $omega(b^*a)=0$. These cases give the displayed inequality, including degenerate forms.
] <co4-xg-proof-cs>

#theorem([GNS representation and its uniqueness])[
  Let $cal(A)$ be a unital $C^*$-algebra and $omega$ a state. There exist a Hilbert space $H_omega$, a unital star representation $pi_omega : cal(A) -> B(H_omega)$, and a unit cyclic vector $xi_omega$ such that $omega(a)=lr(chevron.l  pi_omega (a) xi_omega,xi_omega  chevron.r)$. If $(rho,K,eta)$ is any other cyclic representation implementing $omega$, there is a unique unitary $U : H_omega -> K$ with $U xi_omega=eta$ and $U pi_omega (a)=rho(a)U$ for every $a$.
] <co4-xg-thm-gns>

#proof[
  The idea is to quotient $cal(A)$ by the left ideal of null vectors for $omega(a^* a)$, complete the quotient to a Hilbert space $H_omega$, and let $cal(A)$ act by left multiplication. On $cal(A)$ put $q(a)=omega(a^* a)$. The preceding inequality shows that $N={a:q(a)=0}$ is the null space of the positive semidefinite form $lr(chevron.l  a,b  chevron.r)_omega=omega(b^*a)$, hence a linear subspace. It is a left ideal: since $0 <= c^*c <= norm(c)^2 1$, positivity applied after sandwiching by $a^*$ and $a$ gives
  $ q(c a)=omega(a^* c^* c a) <= norm(c)^2 omega(a^* a). $
  Thus left multiplication descends to $cal(A)/N$. Give this quotient the inner product $lr(chevron.l [a],[b] chevron.r)=omega(b^*a)$ and let $H_omega$ be its Hilbert completion.

  Define $pi_omega (c)[a]=[c a]$. It is well-defined by the left-ideal estimate. The same estimate gives
  $ norm(pi_omega (c)[a])^2 <= norm(c)^2 norm([a])^2, $
  so $pi_omega (c)$ extends boundedly to $H_omega$. Left multiplication is multiplicative. Moreover, on quotient vectors,
  $ lr(chevron.l  pi_omega (c)[a],[b] chevron.r) = omega(b^* c a) = lr(chevron.l [a],pi_omega (c^*)[b] chevron.r), $
  proving $pi_omega (c)^*=pi_omega (c^*)$. The representation is unital because $pi_omega (1)=I$.

  Set $xi_omega=[1]$. Then $norm(xi_omega)^2=omega(1)=1$, and the classes $[a]=pi_omega (a) xi_omega$ are dense by construction. Also
  $ lr(chevron.l  pi_omega (a) xi_omega,xi_omega  chevron.r) = omega(a), $
  which verifies the state identity.

  For uniqueness, define on the dense cyclic subspace
  $ U(pi_omega (a) xi_omega)=rho(a)eta. $
  For $a,b in cal(A)$, both inner products equal $omega(b^*a)$, so this rule is well-defined and isometric; it extends to an isometry $H_omega -> K$. Its range contains the dense cyclic subspace generated by $eta$, hence the extension is unitary. The defining rule gives $U xi_omega=eta$ and intertwines the representations. Density also forces any unitary with these properties to equal $U$.
] <co4-xg-proof-gns>

#example([Evaluation state on a compact space])[
  For a compact Hausdorff space $X$ and $x_0 in X$, the evaluation $omega(f)=f(x_0)$ is a state on $C(X)$. Here $N={f:f(x_0)=0}$, $C(X)/N$ is one-dimensional, and the GNS space is $CC$ with $pi(f)z=f(x_0)z$ and cyclic vector $1$. Thus point evaluation gives a one-dimensional representation, not the representation by multiplication on all of $L^2(X)$.
] <co4-xg-ex-evaluation>

#example([Normalized trace on $M_2(CC)$])[
  Let $cal(A)=M_2(CC)$ and $omega(a)=frac(1,2) op("tr")(a)$. The GNS Hilbert space identifies with $M_2(CC)$ equipped with $lr(chevron.l  x,y  chevron.r)=frac(1,2)op("tr")(y^* x)$; $pi(a) x=a x$ and $xi=I$. Indeed $lr(chevron.l  a x,I  chevron.r)=frac(1,2)op("tr")(a x)$, and the four matrix units are linearly independent, so the cyclic representation is four-dimensional and faithful.
] <co4-xg-ex-trace>

Uniqueness in @co4-xg-thm-gns ensures that the cyclic representation depends only on the state $omega$, not on any choice made in completing $cal(A)/N$. If the algebra is unital, the cyclic unit vector is $xi_omega=[1]$. For a nonunital algebra one may instead extend the state to the unitization or construct the cyclic vector using an approximate identity.

== Commutants and von Neumann Algebras <co4-xg-sec-von-neumann>

#definition([Commutant and operator topologies])[
  For a set $S subset B(H)$ its *commutant* is
  $ S'={T in B(H): T A=A T "for every" A in S}. $
  The *weak operator topology* (WOT) is the topology of pointwise convergence of matrix coefficients: $T_i -> T$ if $lr(chevron.l  T_i x,y  chevron.r) -> lr(chevron.l  T x,y  chevron.r)$ for all $x,y in H$. The *strong operator topology* (SOT) is pointwise norm convergence: $norm(T_i x-T x) -> 0$ for every $x$. A *von Neumann algebra* on $H$ is a unital, self-adjoint subalgebra $cal(M) subset B(H)$ closed in WOT (equivalently in SOT).
] <co4-xg-def-commutant>

If $S$ is self-adjoint, $S'$ is itself a von Neumann algebra. Commutants are WOT-closed because for each fixed $A$, the equation $T A=A T$ is preserved under WOT limits. The double commutant $S''=(S')'$ is consequently a von Neumann algebra whenever $S$ is a unital self-adjoint operator algebra.

#theorem([Bicommutant theorem])[
  If $cal(A) subset B(H)$ is a unital self-adjoint subalgebra, then its WOT closure, its SOT closure, and its double commutant $cal(A)''$ coincide. In particular, a unital self-adjoint subalgebra is a von Neumann algebra exactly when $cal(A)=cal(A)''$.
] <co4-xg-thm-bicommutant>

#reference-note[
  The bicommutant theorem is cited, not proved. Its hypotheses include unitality and self-adjointness; for a non-unital or non-self-adjoint operator space the equality stated here is not asserted. For a unital representation $pi$, $pi(cal(A))''$ is the smallest von Neumann algebra on the representation space containing its image.
]

#example([The diagonal algebra on $ell^2$])[
  Let $D$ be all bounded diagonal operators in the standard basis $(e_n)_(n in NN)$. If $T$ commutes with each rank-one diagonal projection $P_n$, then $T e_n=P_n T e_n$ lies in $CC e_n$; hence $T$ is diagonal. Conversely diagonal operators commute with every element of $D$, so $D'=D$ and $D$ is a maximal abelian von Neumann algebra.
] <co4-xg-ex-diagonal>

== Hilbert-Space Tensor Products <co4-xg-sec-tensor>

#definition([Algebraic and completed tensor products])[
  For complex Hilbert spaces $H,K$, their *algebraic tensor product* $H times.o_"alg" K$ consists of finite linear combinations of pure tensors $x times.o y$, modulo the bilinearity relations. Its inner product is determined by
  $ lr(chevron.l  x times.o y, x' times.o y' chevron.r) = lr(chevron.l  x,x' chevron.r)_H lr(chevron.l  y,y' chevron.r)_K $
  and sesquilinearity. This is positive definite: for any finite sum, place its factors in finite-dimensional subspaces and use orthonormal bases to write its squared norm as a sum of squared coefficients. The *Hilbert tensor product* $H times.o K$ is the completion of $H times.o_"alg" K$ in this norm. Thus an algebraic tensor is a finite sum, whereas a completed tensor may be a limit of such sums.
] <co4-xg-def-tensor>

#theorem([Tensor products of bounded operators])[
  If $T in B(H)$ and $R in B(K)$, the operator defined algebraically by $x times.o y |-> T x times.o R y$ extends uniquely to a bounded operator $T times.o R in B(H times.o K)$, and
  $ norm(T times.o R)=norm(T) norm(R). $
] <co4-xg-thm-tensor-ops>

#proof[
  First consider $T times.o I$. In a finite sum with the $e_j$ orthonormal in the finite-dimensional span of the second tensor factors,
  $
    z &= sum_j x_j times.o e_j \
    norm(z)^2 &= sum_j norm(x_j)^2 \
    norm((T times.o I)z)^2 &= sum_j norm(T x_j)^2 \
      &<= norm(T)^2 norm(z)^2.
  $
  Density gives an extension of norm at most $norm(T)$; pure tensors $x times.o y$ with unit $x,y$ approximating the norm of $T$ show the reverse bound. The same argument applies to $I times.o R$. Their product is $T times.o R$, giving the upper bound. For unit vectors $x,y$ with $norm(T x)$ and $norm(R y)$ arbitrarily close to the respective operator norms, the unit simple tensor $x times.o y$ gives the lower bound. If either operator is zero, equality is immediate.
] <co4-xg-proof-tensor-ops>

#example([A tensor that is not simple])[
  In $CC^2 times.o CC^2$, with orthonormal basis $e_1,e_2$, the vector $Phi=(e_1 times.o e_1+e_2 times.o e_2)/sqrt(2)$ has norm one. It is not a pure tensor: if $x times.o y=Phi$, its coefficient matrix would have rank one, whereas the coefficient matrix of $Phi$ is $I/sqrt(2)$ and has rank two. The Hilbert completion agrees with the algebraic product here because the spaces are finite-dimensional.
] <co4-xg-ex-tensor>

== Symmetric and Antisymmetric Tensor Powers <co4-xg-sec-powers>

For $n >= 1$, permutations act unitarily on $H^(times.o n)$ by permuting factors. For $sigma in S_n$, use the convention
  $ U_sigma (x_1 times.o dots times.o x_n)=x_(sigma^(-1)(1)) times.o dots times.o x_(sigma^(-1)(n)) $
so that $sigma |-> U_sigma$ is a representation.

#definition([Symmetric and exterior powers])[
  The symmetrizer and antisymmetrizer are the orthogonal projections
  $ P_n^+ = frac(1,n!) sum_(sigma in S_n) U_sigma quad "and" quad P_n^- = frac(1,n!) sum_(sigma in S_n) op("sgn")(sigma) U_sigma. $
  The *symmetric tensor power* $H_+^n$ and *antisymmetric tensor power* $H_-^n$ are their ranges in the completed product $H^(times.o n)$. Put $H_+^0=H_-^0=CC$. The algebraic symmetric and exterior powers are the ranges of the same permutation averages in the algebraic $n$-fold tensor product, before completion; the notation $H_plus.minus^n$ without qualification means the Hilbert-space ranges. For $dim(H)=d<infinity$, $H_-^n=0$ for $n>d$.
] <co4-xg-def-powers>

Write $x_1 dot.o dots dot.o x_n := sqrt(n!)P_n^+(x_1 times.o dots times.o x_n)$ for the normalized symmetrized product and $x_1 and dots and x_n := sqrt(n!)P_n^-(x_1 times.o dots times.o x_n)$ for the normalized alternating product; the $sqrt(n!)$ normalization gives norm one to products of distinct orthonormal vectors in the alternating space.

#example([Powers of a two-dimensional space])[
  If $H=CC^2$ with orthonormal basis $e_1,e_2$, then $H_+^2$ has orthonormal basis $e_1 times.o e_1$, $(e_1 times.o e_2+e_2 times.o e_1)/sqrt(2)$, and $e_2 times.o e_2$. The one-dimensional $H_-^2$ is spanned by $(e_1 times.o e_2-e_2 times.o e_1)/sqrt(2)$, and $H_-^3=0$. Thus antisymmetrization annihilates tensor powers above $dim H$, whereas symmetrization keeps every degree nontrivial.
] <co4-xg-ex-powers>

== Bosonic and Fermionic Fock Spaces <co4-xg-sec-fock>

#definition([Fock spaces and finite-particle domain])[
  The *bosonic Fock space* and *fermionic Fock space* over $H$ are the Hilbert direct sums
  $ cal(F)_+(H)=plus.o_(n=0)^infinity H_+^n quad "and" quad cal(F)_-(H)=plus.o_(n=0)^infinity H_-^n. $
  A vector is a sequence $psi=(psi_n)_(n>=0)$ with
  $
    sum_n norm(psi_n)^2 < infinity.
  $
  The vacuum is $Omega=(1,0,dots)$ in the zero-particle sector. The *finite-particle domain* $D_"fin"$ is the algebraic direct sum: sequences with only finitely many nonzero components. It is dense and invariant under the sector-shifting operators defined next.
] <co4-xg-def-fock>

#definition([Creation, annihilation, and their domains])[
  Write $P_(n,+)=P_n^+$ and $P_(n,-)=P_n^-$. On the $n$-particle sector define the creation maps
  $ C_(+,n)(f)psi_n=sqrt(n+1)P_(n+1)^+(f times.o psi_n), quad C_(-,n)(f)psi_n=sqrt(n+1)P_(n+1)^-(f times.o psi_n). $
  The sector map has norm at most $sqrt(n+1)norm(f)$ in either case. Define $C_plus.minus (f)$ on $cal(F)_plus.minus (H)$ as the maximal direct-sum operator: its domain is
  $ D(C_plus.minus (f))={psi: sum_(n>=0) norm(C_(plus.minus,n)(f)psi_n)^2 < infinity}, $
  and its $(n+1)$-sector component is $C_(plus.minus,n)(f)psi_n$. It is closed. Its adjoint $A_plus.minus (f)=C_plus.minus (f)^*$ is the *annihilation operator*, with exact domain
  $ D(A_plus.minus (f))={psi: sum_(n>=0) norm(C_(plus.minus,n)(f)^* psi_(n+1))^2 < infinity}; $
  its $n$-sector output is $C_(plus.minus,n)(f)^*psi_(n+1)$.

  The direct-sum creation operator is closed: convergence of vectors and of their images implies coordinatewise convergence in each sector, with the limiting coordinates still given by the sector maps and square-summable. The finite-particle domain lies in both domains and is a core (dense in graph norm) for these direct-sum operators. The annihilator depends conjugate-linearly on $f$, while creation depends linearly on $f$. For fermions $norm(C_-(f))<=norm(f)$, so both operators are bounded and have domain the whole Fock space. For bosons they are generally unbounded; the maximal domains above, not all of Fock space, are their operator domains.
] <co4-xg-def-create-annihilate>

For a tensor symmetric in its factors, annihilation is contraction in one factor: on $psi_n in H_+^n$ it is $sqrt(n)$ times contraction $x times.o eta |-> lr(chevron.l  x,f  chevron.r) eta$. On the antisymmetric sector the same contraction rule yields the alternating signs. Thus, on normalized products, the formulas are
$ A_+(f)(g_1 dot.o dots dot.o g_n)=sum_(j=1)^n lr(chevron.l  g_j,f  chevron.r) g_1 dot.o dots dot.o hat(g_j) dot.o dots dot.o g_n $
and
$ A_-(f)(g_1 and dots and g_n)=sum_(j=1)^n (-1)^(j-1)lr(chevron.l  g_j,f  chevron.r) g_1 and dots and hat(g_j) and dots and g_n. $
Here the normalized products are those fixed in the preceding section and a hatted factor is omitted. These formulas specify the sector action; the direct-sum domains specify when the infinite sequence of outputs belongs to Fock space.

#theorem([CCR and CAR on finite-particle vectors])[
  On $D_"fin"$, bosonic creation and annihilation satisfy the canonical commutation relations
  $ [A_+(f),A_+(g)]=0, quad [C_+(f),C_+(g)]=0, quad [A_+(f),C_+(g)]=lr(chevron.l  g,f  chevron.r) I. $
  On fermionic Fock space they satisfy the canonical anticommutation relations
  $ {A_-(f),A_-(g)}=0, quad {C_-(f),C_-(g)}=0, quad {A_-(f),C_-(g)}=lr(chevron.l  g,f  chevron.r) I, $
  where $[X,Y]=X Y-Y X$ and ${X,Y}=X Y+Y X$. The bosonic identities are identities on the common invariant domain $D_"fin"$, not identities between bounded operators on all of Fock space. The fermionic operators are bounded, so their CAR extend to all vectors.
] <co4-xg-thm-ccr-car>

#proof[
  It suffices to check normalized symmetric or alternating products, which span a dense subspace of each particle sector; on each fixed sector all maps and their compositions here are bounded, so the identities extend to the sector closures. In the symmetric case, creation appends a factor to the normalized symmetrized product and annihilation is the sum of single-factor contractions displayed above. Applying annihilation to a product with a newly appended $g$ gives one term $lr(chevron.l  g,f  chevron.r) psi$ from contracting that factor; all other terms are precisely creation by $g$ after annihilation of one of the old factors. Hence
  $ A_+(f)C_+(g)psi=C_+(g)A_+(f)psi+lr(chevron.l  g,f  chevron.r) psi. $
  Two creations commute because normalized symmetric products are unchanged by exchanging the appended factors; two contractions commute because deleting two factors in either order produces the same terms. This proves all three CCR identities.

  In the alternating case, appending a factor changes sign when it is moved past an existing factor. Contracting the first factor of $g and psi$ gives the term $lr(chevron.l  g,f  chevron.r) psi$; contractions of factors inside $psi$ acquire a minus sign when $g$ is restored to the first position. Thus
  $ A_-(f)C_-(g)psi=lr(chevron.l  g,f  chevron.r) psi-C_-(g)A_-(f)psi. $
  In the alternating product, exchanging two factors reverses the sign ($f and g and psi = -g and f and psi$, while two identical factors force the product to vanish, $f and f and psi = 0$), so the two orderings cancel in the sum: $(C_-(f) C_-(g) + C_-(g) C_-(f)) psi = f and g and psi + g and f and psi = 0$ (and $C_-(f)^2 psi = 0$). Taking adjoints---or noting directly that deleting two factors in opposite orders shifts the position sign by one transposition---likewise shows that two contractions anticommute: ${A_-(f), A_-(g)} = 0$. These identities prove the CAR on $D_"fin"$. In particular, setting $g=f$ in the CAR shows $C_-(f)^*C_-(f)+C_-(f)C_-(f)^*=norm(f)^2I$ on the dense finite-particle subspace, which gives the bound $norm(C_-(f))<=norm(f)$ and its bounded extension. The adjoint has the same bound. The domain and core claims follow by truncating the direct-sum sequence: truncations converge both in norm and in the graph norm whenever the defining sum of squared sector outputs is finite.
] <co4-xg-proof-ccr-car>

#example([One bosonic and one fermionic mode])[
  For $H=CC$ with unit vector $e$, the bosonic Fock space has basis $e_0=Omega$ and $e_n=e^(times.o n)$ for $n>=1$, and
  $ C_+(e)e_n=sqrt(n+1)e_(n+1), quad A_+(e)e_n=sqrt(n)e_(n-1), quad A_+(e)e_0=0. $
  Consequently, the vector expansion and exact domains are described by
  $
    psi &= sum_n c_n e_n \
    D(C_+(e)) &= {psi: sum_(n>=0) (n+1)|c_n|^2 < infinity} \
    D(A_+(e)) &= {psi: sum_(n>=0) n|c_n|^2 < infinity}.
  $
  In contrast, the fermionic Fock space is $CC plus.o CC e$, with only vacuum $Omega$ and one-particle vector $e$: $C_-(e)Omega=e$, $C_-(e)e=0$, $A_-(e)e=Omega$, and $A_-(e)Omega=0$. The fermionic operators are bounded matrices, while the bosonic norms on $e_n$ grow as $sqrt(n)$.
] <co4-xg-ex-one-mode>

#remark([Operator domains and the limits of the relations])[
  The CCR and CAR above are first proved on $D_"fin"$. Because the bosonic operators can be unbounded, a product $A C$ has domain ${psi in D(C): C psi in D(A)}$, and $C A$ has domain ${psi in D(A): A psi in D(C)}$. Their commutator is defined on the intersection of these two product domains, not necessarily on $D(A) inter D(C)$ or all of Fock space. By contrast, antisymmetry yields the uniform bound $norm(C_-(f))<=norm(f)$, extending the CAR to all of $cal(F)_-(H)$.
] <co4-xg-rem-domains>

== Exercises <co4-xg-sec-exercises>

#exercise([Faithfulness and the GNS representation])[(foundational) Show that a faithful state $omega$ (meaning $omega(a^* a)>0$ for each nonzero $a$) has a faithful GNS representation. For $cal(A)=M_2(CC)$, use the vector state $omega(a)=lr(chevron.l  a e_1,e_1  chevron.r)$ to compute its GNS representation and verify that the representation is faithful although the state is not.] <co4-xg-exer-faithful>

#exercise([A commutant calculation])[On $H=CC^2$, let $S$ be the projection onto $CC e_1$. Compute $S'$ and $S''$ explicitly, and decide whether the unital algebra generated by $S$ is a von Neumann algebra.] <co4-xg-exer-commutant>

#exercise([Tensor product completion])[For infinite-dimensional Hilbert spaces $H,K$, exhibit a Cauchy sequence of algebraic tensors whose limit in $H times.o K$ is not a finite sum of pure tensors. Explain why no such example exists when both factors are finite-dimensional.] <co4-xg-exer-completion>

#exercise([Fermionic occupation basis])[Let $e_1,dots,e_d$ be an orthonormal basis of a finite-dimensional $H$. Use the CAR to prove that the vectors $C_-(e_(i_1)) dots C_-(e_(i_k))Omega$, for $i_1<dots<i_k$, form an orthonormal basis of $cal(F)_-(H)$. Deduce its dimension.] <co4-xg-exer-occupation>

#exercise([Bosonic domain test])[In one-mode bosonic Fock space, for $s>frac(1,2)$ let
  $
    Z_s = sum_(n>=0) (n+1)^(-2s)
  $
  and $c_n=Z_s^(-1/2)(n+1)^(-s)$. Determine exactly for which $s$ the normalized vector
  $
    psi = sum_n c_n e_n
  $
  belongs to $D(A_+(e))$ and $D(C_+(e))$.]
<co4-xg-exer-boson-domain>

== Proof Status and Sources <co4-xg-sec-sources>

#reference-note[
  *Complete proofs in these notes:* Cauchy--Schwarz for a positive functional; the GNS construction including boundedness, the star-property, cyclicity and uniqueness; the norm formula for tensor products of bounded Hilbert-space operators; the finite-particle CCR/CAR calculation and the direct-sum core argument. The commutant and tensor examples are also computed in the text.

  *Cited-only results:* the Gelfand--Naimark concrete representation theorem, contractivity of $C^*$-algebra representations, isometry of injective representations, and the bicommutant theorem. Positivity and the elementary structure of $C^*$-algebras are assumed as background, and the spectral theorem and functional calculus are imported from Note C.

  *Pointers:* G. J. Murphy, $C^*$-Algebras and Operator Theory, for states and representations; O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 1*, 2nd ed., Chapter 2 (including the GNS construction); R. V. Kadison and J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras*, Vols. I--II, for representations, commutants and von Neumann algebras; M. Takesaki, *Theory of Operator Algebras I*, Chapter I, for the bicommutant theorem; M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Chapter II, for Hilbert-space tensor products; and Bratteli--Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*, Chapter 5, for CCR/CAR and Fock representations.
] <co4-xg-ref-sources>

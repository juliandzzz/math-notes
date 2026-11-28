#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note

= Sheaf Cohomology, Serre Duality, Riemann--Roch, and Etale Cohomology <p10-note-cohomology-rr-etale>

Local algebra on schemes (#part-ref(<ag-unit-schemes>, [Part X, Sheaves and Schemes]), #part-ref(<ag-extA-scheme-constructions>, [Part X Extended Note 1])) controls germs and stalks, whereas global geometric questions---how many sections a line bundle admits, how subvarieties intersect, and how many rational points a variety has over a finite field---are governed by cohomology. This note develops four foundational pillars of modern cohomological algebraic geometry: *derived-functor sheaf cohomology* and Serre's affine and projective theorems; *Serre duality*, the *Riemann--Roch theorem*, and the *Riemann--Hurwitz formula* on smooth projective curves; *intersection theory*, Chow rings, Chern and Todd classes, and the *Hirzebruch--* and *Grothendieck--Riemann--Roch theorems*; and Grothendieck's *#("\u{00E9}")tale cohomology*, $ell$-adic representations, the *Grothendieck--Lefschetz trace formula*, and the *Weil conjectures*.

== Sheaf Cohomology on Schemes and Serre's Theorems <p10-cre-sec-sheaf-cohomology>

The global sections functor $Gamma(X, -) : op("Ab")(X) -> op("Ab")$ on a topological space $X$ is left exact, but surjections of sheaves need not remain surjective on global sections. Derived functors (#part-ref(<co4-unit-homalg>, [Part V Chapter 5]), #part-ref(<p5-note-derived>, [Part V Extended Note 3])) systematically measure this obstruction.

#definition("Sheaf cohomology and flasque sheaves")[
  Let $(X, cal(O)_X)$ be a ringed space. Both $op("Ab")(X)$ and $op("Mod")(cal(O)_X)$ are Grothendieck abelian categories and therefore have enough injectives.
  + For $cal(F) in op("Ab")(X)$, the *$i$-th sheaf cohomology group* is the $i$-th right derived functor of global sections,
    $ H^i (X, cal(F)) := R^i Gamma(X, cal(F)) = H^i (Gamma(X, cal(I)^bullet)), $
    where $0 -> cal(F) -> cal(I)^0 -> cal(I)^1 -> dots.c$ is any injective resolution in $op("Ab")(X)$.
  + A sheaf $cal(F)$ on $X$ is *flasque* (flabby) if the restriction map $cal(F)(X) -> cal(F)(U)$ is surjective for every open subset $U subset.eq X$ (equivalently, $cal(F)(V) -> cal(F)(U)$ is surjective for all open $U subset.eq V$).
  + The *Godement sheaf* $cal(G)^0 (cal(F))(U) := product_(x in U) cal(F)_x$ is flasque and receives a canonical injection $cal(F) arrow.r.hook cal(G)^0 (cal(F))$; iterating on cokernels yields the canonical flasque *Godement resolution* $0 -> cal(F) -> cal(G)^0 (cal(F)) -> cal(G)^1 (cal(F)) -> dots.c$.
] <p10-cre-def-sheaf-cohomology>

#lemma("Flasque acyclicity and independence of category")[
  Let $0 -> cal(F)' -> cal(F) -> cal(F)'' -> 0$ be a short exact sequence in $op("Ab")(X)$ with $cal(F)'$ flasque. Then:
  + $0 -> cal(F)'(U) -> cal(F)(U) -> cal(F)''(U) -> 0$ is exact for every open $U subset.eq X$, and if $cal(F)$ is also flasque then $cal(F)''$ is flasque.
  + Every injective object of $op("Ab")(X)$ or $op("Mod")(cal(O)_X)$ is flasque.
  + Every flasque sheaf $cal(F)$ satisfies $H^i (X, cal(F)) = 0$ for all $i > 0$. Consequently, $H^i (X, cal(F))$ can be computed by any flasque resolution, and for $cal(F) in op("Mod")(cal(O)_X)$ the derived functors of $Gamma(X, -)$ in $op("Mod")(cal(O)_X)$ and $op("Ab")(X)$ coincide.
] <p10-cre-lem-flasque-acyclic>

#proof[
  *(1)* Fix open $U subset.eq X$ and $s'' in cal(F)''(U)$. Consider pairs $(V, s)$ with $V subset.eq U$ open and $s in cal(F)(V)$ lifting $s''|_V$, partially ordered by inclusion and restriction. By the sheaf axiom, chains have upper bounds, so Zorn's lemma yields a maximal pair $(V, s)$. If $V != U$, pick $x in U without V$; by stalkwise surjectivity there exist an open neighborhood $W subset.eq U$ of $x$ and $t in cal(F)(W)$ lifting $s''|_W$. On $V inter W$, the difference $s|_(V inter W) - t|_(V inter W)$ lies in $cal(F)'(V inter W)$, which extends by flasqueness of $cal(F)'$ to some $r in cal(F)'(W)$. Replacing $t$ by $t + r$ makes $s$ and $t$ agree on $V inter W$, so they glue to a lift on $V union W$, contradicting maximality. Thus $V = U$ and $cal(F)(U) -> cal(F)''(U)$ is surjective. If $cal(F)$ is also flasque, the composite $cal(F)(X) arrow.r.twohead cal(F)(U) arrow.r.twohead cal(F)''(U)$ factors through $cal(F)''(X) -> cal(F)''(U)$, so $cal(F)''$ is flasque.
  *(2)* Let $j : U arrow.r.hook X$ be open and let $cal(R)$ denote either $ZZ_X$ or $cal(O)_X$. The extension by zero $j_! (cal(R)|_U) arrow.r.hook cal(R)$ is a monomorphism in $op("Mod")(cal(R))$. If $cal(I)$ is injective in $op("Mod")(cal(R))$, applying $op("Hom")_(cal(R))(-, cal(I))$ shows that $cal(I)(X) = op("Hom")_(cal(R))(cal(R), cal(I)) -> op("Hom")_(cal(R))(j_! (cal(R)|_U), cal(I)) = cal(I)(U)$ is surjective.
  *(3)* Embed a flasque sheaf $cal(F)$ into an injective sheaf $cal(I)$ with quotient $cal(Q) := cal(I) / cal(F)$. By (2) and (1), $cal(I)$ and $cal(Q)$ are flasque and $0 -> cal(F)(X) -> cal(I)(X) -> cal(Q)(X) -> 0$ is exact. The long exact cohomology sequence gives $H^1 (X, cal(F)) = op("coker")(cal(I)(X) -> cal(Q)(X)) = 0$ (for every flasque $cal(F)$) and $H^i (X, cal(F)) tilde.equiv H^(i - 1)(X, cal(Q))$ for $i >= 2$; induction on $i$ yields $H^i (X, cal(F)) = 0$ for all $i > 0$. Since flasque sheaves are $Gamma(X, -)$-acyclic in both $op("Ab")(X)$ and $op("Mod")(cal(O)_X)$, any injective resolution in $op("Mod")(cal(O)_X)$ is a flasque resolution in $op("Ab")(X)$ and hence computes the same cohomology.
] <p10-cre-proof-flasque-acyclic>

#definition("\u{010C}ech cohomology")[
  Let $cal(U) = {U_alpha}_(alpha in I)$ be an open cover of $X$ with a chosen total order on $I$, and write $U_(alpha_0 dots.c alpha_p) := U_(alpha_0) inter dots.c inter U_(alpha_p)$. For $cal(F) in op("Ab")(X)$, the *#("\u{010C}")ech cochain complex* $C^bullet (cal(U), cal(F))$ has terms
  $ C^p (cal(U), cal(F)) := product_(alpha_0 < dots.c < alpha_p) cal(F)(U_(alpha_0 dots.c alpha_p)) quad (p >= 0), $
  and coboundary $d^p : C^p (cal(U), cal(F)) -> C^(p + 1)(cal(U), cal(F))$ defined by
  $ (d^p s)_(alpha_0 dots.c alpha_(p + 1)) := sum_(j = 0)^(p + 1) (-1)^j s_(alpha_0 dots.c hat(alpha)_j dots.c alpha_(p + 1)) |_(U_(alpha_0 dots.c alpha_(p + 1))). $
  Since $d^(p + 1) compose d^p = 0$, this defines the *#("\u{010C}")ech cohomology groups* $accent(H, caron)^p (cal(U), cal(F)) := H^p (C^bullet (cal(U), cal(F)))$. By the sheaf axiom, $accent(H, caron)^0 (cal(U), cal(F)) = cal(F)(X) = H^0 (X, cal(F))$.
] <p10-cre-def-cech>

#theorem("Serre's affine vanishing and criterion for affineness")[
  + *(Affine vanishing)* For any affine scheme $X = op("Spec") A$ and any quasicoherent $cal(O)_X$-module $cal(F) = tilde(M)$,
    $ H^i (op("Spec") A, tilde(M)) = 0 quad "for all" i > 0. $
  + *(Serre's criterion for affineness)* A Noetherian scheme $X$ (more generally, any quasi-compact quasi-separated scheme) is affine if and only if $H^1 (X, cal(I)) = 0$ for every quasicoherent sheaf of ideals $cal(I) subset.eq cal(O)_X$ (equivalently, $H^i (X, cal(F)) = 0$ for all $i > 0$ and all quasicoherent $cal(F)$).
] <p10-cre-thm-serre-affine>

#proof[
  *(1)* We give the proof for Noetherian $A$ (for arbitrary commutative $A$, the augmented #("\u{010C}")ech complex $0 -> M -> C^bullet (cal(U), tilde(M))$ of any finite principal cover $cal(U) = {D(f_1), ..., D(f_r)}$ is exact---check at each prime $frak(p) in op("Spec") A$ by picking $f_j in.not frak(p)$, which is a unit in $A_(frak(p))$ and supplies a contracting homotopy---and basis acyclicity via the #("\u{010C}")ech-to-derived spectral sequence yields $H^i (op("Spec") A, tilde(M)) = 0$; see Stacks Project, Tag 01XB). Choose an injective resolution $0 -> M -> I^0 -> I^1 -> dots.c$ in $op("Mod")(A)$. Because localization is exact (#part-ref(<ag-unit-localization>, [Part X, Localization])), $0 -> tilde(M) -> tilde(I)^0 -> tilde(I)^1 -> dots.c$ is exact in $op("Mod")(cal(O)_X)$ with global sections $0 -> M -> I^0 -> I^1 -> dots.c$. By @p10-cre-lem-flasque-acyclic, it suffices to show $tilde(I)$ is flasque for every injective $A$-module $I$. Over a Noetherian ring $A$, every injective module decomposes as a direct sum of indecomposable injectives $E(A / frak(p))$ (Matlis), and on a Noetherian space direct sums of flasque sheaves are flasque. For $E = E(A / frak(p))$ and any $f in A$, either $f in.not frak(p)$ (in which case multiplication by $f$ is an automorphism of $E$, so $E -> E_f$ is an isomorphism) or $f in frak(p)$ (in which case every element of $E$ is annihilated by a power of $frak(p)$, hence by a power of $f$, so $E_f = 0$). Hence for any open $U = union.big_alpha D(f_alpha) subset.eq op("Spec") A$, the sheaf equalizer on ${D(f_alpha)}$ gives $tilde(E)(U) = E$ if $frak(p) in U$ and $tilde(E)(U) = 0$ if $frak(p) in.not U$; the restriction $tilde(E)(X) -> tilde(E)(U)$ is therefore either $op("id")_E$ or $E -> 0$, so $tilde(E)$ (and hence $tilde(I)$) is flasque, yielding $H^i (op("Spec") A, tilde(M)) = H^i (I^bullet) = 0$ for $i > 0$.
  *(2)* The forward implication is (1). Conversely, assume $X$ is quasi-compact and quasi-separated (in particular, any Noetherian scheme) and $H^1 (X, cal(I)) = 0$ for every quasicoherent ideal sheaf $cal(I) subset.eq cal(O)_X$. Set $A := H^0 (X, cal(O)_X)$ and let $phi : X -> op("Spec") A$ be the canonical morphism. For any closed point $x in X$, pick an affine open $U subset.eq X$ containing $x$, let $Z := X without U$, and let $cal(I)_Z, cal(I)_(Z union {x}) subset.eq cal(O)_X$ be the reduced ideal sheaves of $Z$ and $Z union {x}$. The exact sequence $0 -> cal(I)_(Z union {x}) -> cal(I)_Z -> k(x) -> 0$ and $H^1 (X, cal(I)_(Z union {x})) = 0$ give a global section $f in H^0 (X, cal(I)_Z) subset.eq A$ with $f(x) != 0$ and $f|_Z = 0$. Hence $x in X_f subset.eq U$, so $X_f = U_(f|_U)$ is affine. Because every nonempty closed subset of a quasi-compact scheme contains a closed point, the affine opens $X_f$ ($f in A$) cover $X$; by quasi-compactness, finitely many $X_(f_1), ..., X_(f_r)$ cover $X$. Let $cal(K)_r := ker(cal(O)_X^(plus.o r) -> cal(O)_X)$ for the surjection $(a_1, ..., a_r) |-> sum_j a_j f_j$. Letting $cal(I)_k := op("im")(cal(O)_X^(plus.o k) -> cal(O)_X)$ ($1 <= k <= r$), the kernel $cal(K)_k$ sits in short exact sequences $0 -> cal(K)_(k - 1) -> cal(K)_k -> cal(J)_k -> 0$ where $cal(J)_k = ker(cal(O)_X -> cal(I)_k / cal(I)_(k - 1))$ is a quasicoherent ideal sheaf. By induction on $k$, $H^1 (X, cal(K)_r) = 0$, so $A^r -> A$ is surjective and there exist $a_1, ..., a_r in A$ with $sum_(j = 1)^r a_j f_j = 1$. Thus ${D(f_j)}$ covers $op("Spec") A$, and over each $D(f_j)$ we have $phi^(-1)(D(f_j)) = X_(f_j)$ affine with $cal(O)_X (X_(f_j)) tilde.equiv A_(f_j)$ (since $X$ is quasi-compact and quasi-separated). Therefore $phi$ is an isomorphism and $X$ is affine.
] <p10-cre-proof-serre-affine>

#theorem("Leray's theorem and \u{010C}ech--derived isomorphism on separated schemes")[
  + *(Leray's theorem)* Let $cal(U) = {U_alpha}_(alpha in I)$ be an open cover of a topological space $X$, and let $cal(F) in op("Ab")(X)$ be *$cal(U)$-acyclic*, meaning $H^q (U_(alpha_0 dots.c alpha_p), cal(F)) = 0$ for all $q > 0$ and all finite intersections $U_(alpha_0 dots.c alpha_p)$. Then there is a natural isomorphism
    $ accent(H, caron)^i (cal(U), cal(F)) tilde.equiv H^i (X, cal(F)) quad "for all" i >= 0. $
  + *(Separated schemes via affine covers)* If $X$ is a separated scheme, $cal(F)$ is a quasicoherent $cal(O)_X$-module, and $cal(U) = {U_alpha}$ is an open affine cover of $X$, then $accent(H, caron)^i (cal(U), cal(F)) tilde.equiv H^i (X, cal(F))$ for all $i >= 0$.
] <p10-cre-thm-leray-cech>

#proof[
  *(1)* First consider any flasque sheaf $cal(G)$ on $X$, and form the sheafified #("\u{010C}")ech complex $cal(C)^p (cal(U), cal(G)) := product_(alpha_0 < dots.c < alpha_p) (j_(alpha_0 dots.c alpha_p))_* (cal(G)|_(U_(alpha_0 dots.c alpha_p)))$, where $j_(alpha_0 dots.c alpha_p) : U_(alpha_0 dots.c alpha_p) arrow.r.hook X$ is the open immersion. On every open $V subset.eq U_beta$, the augmented complex $0 -> cal(G)(V) -> cal(C)^0 (cal(U), cal(G))(V) -> cal(C)^1 (cal(U), cal(G))(V) -> dots.c$ is contractible via the homotopy $(h s)_(alpha_0 dots.c alpha_(p - 1)) := s_(beta alpha_0 dots.c alpha_(p - 1))$ (extended alternatingly in the indices), so $0 -> cal(G) -> cal(C)^bullet (cal(U), cal(G))$ is an exact sequence of sheaves. Because the restriction and open pushforward of a flasque sheaf are flasque and arbitrary products of flasque sheaves are flasque, every $cal(C)^p (cal(U), cal(G))$ is flasque. Applying @p10-cre-lem-flasque-acyclic (1) inductively to the short exact sequences splitting $0 -> cal(G) -> cal(C)^bullet (cal(U), cal(G))$ shows that taking global sections remains exact, so $accent(H, caron)^i (cal(U), cal(G)) = 0$ for all $i > 0$.
  Now let $cal(F)$ be $cal(U)$-acyclic and embed it into a flasque sheaf $cal(G)$ (e.g. $cal(G) = cal(G)^0 (cal(F))$) with exact sequence $0 -> cal(F) -> cal(G) -> cal(Q) -> 0$. On every finite intersection $V = U_(alpha_0 dots.c alpha_p)$, $H^1 (V, cal(F)) = 0$ implies that $0 -> cal(F)(V) -> cal(G)(V) -> cal(Q)(V) -> 0$ is exact, and the long exact sequence on $V$ yields $H^q (V, cal(Q)) tilde.equiv H^(q + 1)(V, cal(F)) = 0$ for all $q > 0$, so $cal(Q)$ is also $cal(U)$-acyclic. Taking products over all finite intersections gives a short exact sequence of cochain complexes $0 -> C^bullet (cal(U), cal(F)) -> C^bullet (cal(U), cal(G)) -> C^bullet (cal(U), cal(Q)) -> 0$. Comparing its long exact cohomology sequence with the derived-functor long exact sequence of $0 -> cal(F) -> cal(G) -> cal(Q) -> 0$ gives $accent(H, caron)^0 (cal(U), cal(F)) = cal(F)(X) = H^0 (X, cal(F))$; for $i = 1$, since $accent(H, caron)^1 (cal(U), cal(G)) = 0 = H^1 (X, cal(G))$, both $accent(H, caron)^1 (cal(U), cal(F))$ and $H^1 (X, cal(F))$ are canonically isomorphic to $op("coker")(cal(G)(X) -> cal(Q)(X))$; and for $i >= 2$, vanishing on $cal(G)$ gives $accent(H, caron)^i (cal(U), cal(F)) tilde.equiv accent(H, caron)^(i - 1)(cal(U), cal(Q)) tilde.equiv H^(i - 1)(X, cal(Q)) tilde.equiv H^i (X, cal(F))$ by induction on $i$.
  *(2)* Because $X$ is separated, the intersection of any two affine opens is affine (#part-ref(<ag-extA-scheme-constructions>, [Part X Extended Note 1])), so by induction every finite intersection $U_(alpha_0 dots.c alpha_p)$ is affine. The restriction of a quasicoherent sheaf to an affine open is quasicoherent, so $H^q (U_(alpha_0 dots.c alpha_p), cal(F)) = 0$ for all $q > 0$ by @p10-cre-thm-serre-affine (1). Applying (1) finishes the proof.
] <p10-cre-proof-leray-cech>

#theorem("Cohomology of projective space and Serre's finiteness and vanishing theorems")[
  Let $A$ be a Noetherian ring and $PP_A^n := op("Proj") A[x_0, ..., x_n]$ (#part-ref(<ag-unit-projective>, [Part X, Projective Varieties])).
  + *(Cohomology of $PP_A^n$)* Set $S := A[x_0, ..., x_n]$. For $n = 0$, $PP_A^0 = op("Spec") A$ has $H^0 (PP_A^0, cal(O)(m)) tilde.equiv A$ for all $m in ZZ$ and $H^i = 0$ for $i > 0$. For $n >= 1$ and every $m in ZZ$:
    - $H^0 (PP_A^n, cal(O)(m)) tilde.equiv S_m$ (zero for $m < 0$);
    - $H^i (PP_A^n, cal(O)(m)) = 0$ for $0 < i < n$ and for $i > n$;
    - $H^n (PP_A^n, cal(O)(m)) tilde.equiv [(x_0 dots.c x_n)^(-1) A[x_0^(-1), ..., x_n^(-1)]]_m$, a free $A$-module of rank $binom(-m - 1, n)$ for $m <= -n - 1$ and $0$ for $m >= -n$;
    - the cup product $H^0 (PP_A^n, cal(O)(m)) times H^n (PP_A^n, cal(O)(-n - 1 - m)) -> H^n (PP_A^n, cal(O)(-n - 1)) tilde.equiv A$ is a perfect pairing of finitely generated free $A$-modules.
  + *(Serre's finiteness and vanishing)* Let $X subset.eq PP_A^n$ be a closed subscheme and $cal(F)$ a coherent $cal(O)_X$-module. Then:
    - $H^i (X, cal(F))$ is a finitely generated $A$-module for all $i >= 0$ and vanishes for $i > n$;
    - there exists $n_0 in ZZ$ such that $H^i (X, cal(F)(m)) = 0$ for all $i > 0$ and all $m >= n_0$.
] <p10-cre-thm-serre-proj>

#proof[
  *(1)* Let $cal(U) = {D_+ (x_0), ..., D_+ (x_n)}$ be the standard affine open cover of the separated scheme $PP_A^n$. By @p10-cre-thm-leray-cech (2), $plus.o.big_(m in ZZ) H^i (PP_A^n, cal(O)(m))$ is the $i$-th cohomology of the graded #("\u{010C}")ech complex
  $ 0 -> product_(j = 0)^n S_(x_j) -> product_(j < k) S_(x_j x_k) -> dots.c -> S_(x_0 dots.c x_n) -> 0, $
  which immediately vanishes in degrees $i > n$. The case $n = 0$ is immediate from $PP_A^0 = op("Spec") A$; assume $n >= 1$. The map $S -> product_j S_(x_j)$ is injective with image $ker(d^0)$ (a Laurent polynomial regular in each $x_j$ is a polynomial), giving $H^0 (PP_A^n, cal(O)(m)) = S_m$. In top degree $n$, the image of $d^(n - 1)$ is spanned by Laurent monomials $x_0^(k_0) dots.c x_n^(k_n)$ having at least one $k_j >= 0$, so $H^n$ is free over $A$ on the monomials with all $k_j <= -1$; in degree $m = sum k_j$, these correspond to $x_0^(-1 - a_0) dots.c x_n^(-1 - a_n)$ with $a_j >= 0$ and $sum a_j = -m - n - 1$, giving rank $binom(-m - 1, n)$ for $m <= -n - 1$ and $0$ otherwise, and the stated pairing sends $(x^a, x^(-1 - b))$ to $delta_(a, b) (x_0 dots.c x_n)^(-1)$. Vanishing for $0 < i < n$ (when $n >= 2$) follows by induction on $n$: localizing the *augmented* #("\u{010C}")ech complex $0 -> S -> C^bullet$ at $x_n$ makes it contractible, so $plus.o.big_m H^i (PP_A^n, cal(O)(m))$ is $x_n$-torsion for every $i > 0$. On the other hand, twisting $0 -> cal(O)_(PP^n)(-1) ->^(dot.c x_n) cal(O)_(PP^n) -> cal(O)_(PP^(n - 1)) -> 0$ by $m$ gives $H^(i - 1)(PP^n, cal(O)(m)) -> H^(i - 1)(PP^(n - 1), cal(O)(m)) -> H^i (PP^n, cal(O)(m - 1)) ->^(dot.c x_n) H^i (PP^n, cal(O)(m))$. For $i = 1$, the first map is the surjection $S_m arrow.r.twohead (S / (x_n))_m$; for $2 <= i < n$, $H^(i - 1)(PP^(n - 1), cal(O)(m)) = 0$ by induction. In both cases multiplication by $x_n$ is injective on $plus.o.big_m H^i (PP_A^n, cal(O)(m))$, forcing $H^i (PP_A^n, cal(O)(m)) = 0$.
  *(2)* Pushing forward along the closed immersion $iota : X arrow.r.hook PP_A^n$ preserves coherence, exactness, flasque sheaves, and twisting ($iota_* (cal(F)(m)) = (iota_* cal(F))(m)$), so we reduce to $X = PP_A^n$. Since $cal(U)$ has $n + 1$ opens, $H^i (PP_A^n, cal(F)) = 0$ for $i > n$ for every quasicoherent $cal(F)$. By Serre's theorem on global generation on $PP_A^n$, there exists $q in ZZ$ and a surjection $cal(O)(-q)^(plus.o N) arrow.r.twohead cal(F)$ with coherent kernel $cal(K)$. Twisting by $m in ZZ$ gives $0 -> cal(K)(m) -> cal(O)(m - q)^(plus.o N) -> cal(F)(m) -> 0$ and the exact segment
  $ H^i (PP_A^n, cal(O)(m - q)^(plus.o N)) -> H^i (PP_A^n, cal(F)(m)) -> H^(i + 1)(PP_A^n, cal(K)(m)). $
  We proceed by descending induction on $i$, starting from $i = n + 1$ where all cohomology vanishes. For $i <= n$ (at $m = 0$), the left term is finitely generated over $A$ by (1) and the right term is finitely generated by the inductive hypothesis applied to $cal(K)$; since $A$ is Noetherian (#part-ref(<ag-unit-noetherian>, [Part X, Noetherian Rings])), the middle module $H^i (PP_A^n, cal(F))$ is finitely generated. For $i > 0$, choosing $m >= q - n$ kills $H^i (PP_A^n, cal(O)(m - q)^(plus.o N))$ by (1), and by the inductive hypothesis $H^(i + 1)(PP_A^n, cal(K)(m)) = 0$ for all $m >= m_1$; hence $H^i (PP_A^n, cal(F)(m)) = 0$ for all $m >= max(q - n, m_1)$.
] <p10-cre-proof-serre-proj>

== Serre Duality and the Riemann--Roch Theorem for Curves <p10-cre-sec-serre-rr>

The perfect pairing between $H^0 (PP^n, cal(O)(m))$ and $H^n (PP^n, cal(O)(-n - 1 - m))$ in @p10-cre-thm-serre-proj is not a coincidence: $cal(O)_(PP^n)(-n - 1) tilde.equiv and.big^n Omega_(PP^n / k)^1$ is the canonical bundle of $PP^n$. Serre duality extends this symmetry to every smooth projective variety and supplies the decisive ingredient in the Riemann--Roch theorem.

#definition("Canonical sheaf and dualizing sheaf")[
  Let $X$ be a smooth projective variety of pure dimension $n$ over a field $k$. The *canonical sheaf* of $X$ is the invertible sheaf of top K#("\u{00E4}")hler differentials
  $ omega_X := det(Omega_(X / k)^1) = and.big^n Omega_(X / k)^1. $
  More generally, on a proper scheme $X$ of pure dimension $n$ over $k$, a *dualizing sheaf* is a coherent sheaf $omega_X^circle$ equipped with a trace morphism $op("tr") : H^n (X, omega_X^circle) -> k$ such that for every coherent $cal(F)$, the natural pairing $op("Hom")_(cal(O)_X)(cal(F), omega_X^circle) times H^n (X, cal(F)) -> H^n (X, omega_X^circle) ->^(op("tr")) k$ induces an isomorphism $op("Hom")_(cal(O)_X)(cal(F), omega_X^circle) tilde.equiv H^n (X, cal(F))^or$. For smooth projective $X$, $omega_X^circle tilde.equiv omega_X$.
] <p10-cre-def-canonical-sheaf>

#theorem("Serre duality")[
  Let $X$ be a smooth projective variety of pure dimension $n$ over a field $k$. Then for every coherent $cal(O)_X$-module $cal(F)$ and every $0 <= i <= n$, the Yoneda pairing followed by the trace map $op("tr") : H^n (X, omega_X) -> k$ induces a functorial isomorphism of finite-dimensional $k$-vector spaces
  $ H^i (X, cal(F))^or tilde.equiv op("Ext")_(cal(O)_X)^(n - i)(cal(F), omega_X). $
  In particular, if $cal(E)$ is locally free of finite rank on $X$, then
  $ H^i (X, cal(E))^or tilde.equiv H^(n - i)(X, cal(E)^or times.o_(cal(O)_X) omega_X). $
  More generally, for any projective Cohen--Macaulay scheme $X$ of pure dimension $n$ over $k$, the same isomorphisms hold with the dualizing sheaf $omega_X^circle$ in place of $omega_X$.
] <p10-cre-thm-serre-duality>

#proof-sketch[
  *Step 1 ($X = PP_k^n$).* For $n = 0$ both sides vanish for $i > 0$ and agree for $i = 0$; assume $n >= 1$. The Euler exact sequence $0 -> Omega_(PP^n / k)^1 -> cal(O)(-1)^(plus.o (n + 1)) -> cal(O) -> 0$ yields $omega_(PP^n) tilde.equiv cal(O)(-n - 1)$ by taking determinants. For $cal(F) = cal(O)(m)$, @p10-cre-thm-serre-proj (1) gives $H^i (PP^n, cal(O)(m))^or tilde.equiv H^(n - i)(PP^n, cal(O)(-n - 1 - m)) = op("Ext")^(n - i)(cal(O)(m), omega_(PP^n))$ for all $i$. Both sides $T^j (cal(F)) := H^(n - j)(PP^n, cal(F))^or$ and $op("Ext")^j (cal(F), omega_(PP^n))$ are contravariant $delta$-functors on coherent sheaves that are left exact in degree $j = 0$, hence agree at $j = 0$ on any coherent $cal(F)$ by taking kernels on a two-term presentation $cal(O)(-q')^(plus.o N') -> cal(O)(-q)^(plus.o N) -> cal(F) -> 0$. For $j > 0$, both are coeffaceable: choosing a surjection $cal(O)(-q)^(plus.o N) arrow.r.twohead cal(F)$ with $q >> 0$ kills $op("Ext")^j (cal(O)(-q), omega_(PP^n)) tilde.equiv H^j (PP^n, cal(O)(q - n - 1))$ by @p10-cre-thm-serre-proj and kills $T^j (cal(O)(-q)) = H^(n - j)(PP^n, cal(O)(-q))^or$ (for $0 < j < n$ by intermediate vanishing, and for $j = n$ because $H^0 (PP^n, cal(O)(-q)) = 0$ for $q > 0$ when $n >= 1$). Grothendieck's universal $delta$-functor theorem therefore yields $T^j tilde.equiv op("Ext")^j (-, omega_(PP^n))$ for all $j >= 0$.
  *Step 2 (Closed immersion $iota : X arrow.r.hook PP_k^N$ of codimension $r = N - n$).* For smooth $X$, $iota$ is a regular embedding, so the local Koszul resolution of $iota_* cal(O)_X$ over $cal(O)_(PP^N)$ shows that the sheaf $op("Ext")$-groups $underline(op("Ext"))_(cal(O)_(PP^N))^j (iota_* cal(O)_X, omega_(PP^N))$ vanish for $j != r$, while for $j = r$ the adjunction isomorphism identifies $underline(op("Ext"))_(cal(O)_(PP^N))^r (iota_* cal(O)_X, omega_(PP^N)) tilde.equiv iota_* (omega_(PP^N)|_X times.o det cal(N)_(X / PP^N)) tilde.equiv iota_* omega_X$. (For an arbitrary projective Cohen--Macaulay scheme $X$, concentration of $underline(op("Ext"))^j (iota_* cal(O)_X, omega_(PP^N))$ at $j = r$ follows from the Auslander--Buchsbaum formula and depth over the regular local rings of $PP_k^N$, with $underline(op("Ext"))^r tilde.equiv iota_* omega_X^circle$.) The change-of-rings spectral sequence collapses to
  $ op("Ext")_(cal(O)_X)^(n - i)(cal(F), omega_X) tilde.equiv op("Ext")_(cal(O)_(PP^N))^(N - i)(iota_* cal(F), omega_(PP^N)) tilde.equiv H^i (PP_k^N, iota_* cal(F))^or tilde.equiv H^i (X, cal(F))^or. $
  Finally, when $cal(E)$ is locally free, $op("Hom")_(cal(O)_X)(cal(E), -) tilde.equiv Gamma(X, cal(E)^or times.o -)$; because $cal(E)^or times.o -$ is right adjoint to the exact functor $cal(E) times.o -$, it preserves injectives, giving $op("Ext")^(n - i)(cal(E), omega_X) tilde.equiv H^(n - i)(X, cal(E)^or times.o omega_X)$.
] <p10-cre-proof-serre-duality>

We now specialize to curves, where Serre duality combines with elementary exact sequences to yield a completely self-contained proof of Riemann--Roch.

#definition("Weil and Cartier divisors, genus, and Euler characteristic on curves")[
  Let $C$ be a smooth projective connected curve over an algebraically closed field $k$ with function field $K(C)$.
  + A *Weil divisor* on $C$ is a formal finite integer linear combination $D = sum_(P in C(k)) n_P [P] in op("Div")(C)$, with *degree* $deg(D) := sum_P n_P$. It is *effective* ($D >= 0$) if $n_P >= 0$ for all $P$. For $f in K(C)^times$, the *principal divisor* is $op("div")(f) := sum_P v_P (f) [P]$, where $v_P$ is the discrete valuation of the DVR $cal(O)_(C, P)$ (#part-ref(<ant3-unit03>, [Part X, Dedekind Domains])); two divisors are *linearly equivalent* ($D tilde.op D'$) if $D - D' = op("div")(f)$.
  + Because the local ring $cal(O)_(C, P)$ at every closed point $P in C(k)$ is a DVR (hence a UFD), Weil divisors coincide with *Cartier divisors* $H^0 (C, cal(K)_C^times / cal(O)_C^times)$. Each $D in op("Div")(C)$ defines an invertible subsheaf $cal(O)_C (D) subset.eq cal(K)_C$ by
    $ cal(O)_C (D)(U) := {f in K(C)^times : (op("div")(f) + D)|_U >= 0} union {0} quad (U != emptyset), quad cal(O)_C (D)(emptyset) := 0, $
    inducing an isomorphism $op("Cl")(C) := op("Div")(C) / op("PDiv")(C) tilde.equiv op("Pic")(C)$, $[D] |-> [cal(O)_C (D)]$.
  + Write $h^i (D) := dim_k H^i (C, cal(O)_C (D))$. Since $dim C = 1$, $H^i (C, cal(F)) = 0$ for $i >= 2$ for every quasicoherent sheaf $cal(F)$ (by @p10-cre-thm-leray-cech (2), as a smooth projective curve is covered by two affine opens; more generally for all abelian sheaves by Grothendieck vanishing on Noetherian spaces). The *Euler characteristic* of $cal(O)_C (D)$ is
    $ chi(cal(O)_C (D)) := h^0 (D) - h^1 (D). $
    The *genus* of $C$ is $g := h^1 (cal(O)_C) = h^0 (omega_C)$ (by @p10-cre-thm-serre-duality), and a *canonical divisor* is any divisor $K_C$ with $cal(O)_C (K_C) tilde.equiv omega_C$.
] <p10-cre-def-divisors-curves>

#theorem("Riemann--Roch theorem for smooth projective curves")[
  Let $C$ be a smooth projective connected curve of genus $g$ over an algebraically closed field $k$. For every divisor $D in op("Div")(C)$,
  $ h^0 (D) - h^0 (K_C - D) = deg(D) + 1 - g. $
] <p10-cre-thm-riemann-roch>

#proof[
  First, because $C$ is projective, integral, and $k = overline(k)$, every global regular function on $C$ is constant, so $h^0 (cal(O)_C) = 1$ and $chi(cal(O)_C) = h^0 (cal(O)_C) - h^1 (cal(O)_C) = 1 - g$.
  Next, fix any divisor $D$ and any closed point $P in C(k)$. The ideal sheaf $cal(O)_C (-P)$ of $P$ sits in the short exact sequence $0 -> cal(O)_C (-P) -> cal(O)_C -> k(P) -> 0$, where $k(P)$ is the skyscraper sheaf with stalk $k$ at $P$. Tensoring with the invertible (hence flat) sheaf $cal(O)_C (D)$ preserves exactness and yields
  $ 0 -> cal(O)_C (D - P) -> cal(O)_C (D) -> k(P) -> 0, $
  using $cal(O)_C (D) times.o_(cal(O)_C) k(P) tilde.equiv k(P)$. Because $k(P)$ is flasque, $H^1 (C, k(P)) = 0$ by @p10-cre-lem-flasque-acyclic, and all cohomology groups are finite-dimensional by @p10-cre-thm-serre-proj (2). The long exact cohomology sequence therefore terminates as
  $ 0 -> H^0 (C, cal(O)_C (D - P)) -> H^0 (C, cal(O)_C (D)) -> k -> H^1 (C, cal(O)_C (D - P)) -> H^1 (C, cal(O)_C (D)) -> 0. $
  Taking the alternating sum of dimensions gives $chi(cal(O)_C (D)) - chi(cal(O)_C (D - P)) = dim_k k = 1$.
  Writing $D = sum_P n_P [P]$ and inducting on $sum_P |n_P|$ by adding or subtracting one point $[P]$ at a time from $D = 0$, we obtain the Riemann--Roch Euler-characteristic formula
  $ chi(cal(O)_C (D)) = chi(cal(O)_C) + deg(D) = deg(D) + 1 - g. $
  Finally, @p10-cre-thm-serre-duality applied to the invertible sheaf $cal(O)_C (D)$ on the $1$-dimensional smooth projective variety $C$ gives
  $ h^1 (D) = dim_k H^1 (C, cal(O)_C (D)) = dim_k H^0 (C, cal(O)_C (D)^or times.o omega_C) = dim_k H^0 (C, cal(O)_C (K_C - D)) = h^0 (K_C - D). $
  Substituting $h^1 (D) = h^0 (K_C - D)$ into $h^0 (D) - h^1 (D) = deg(D) + 1 - g$ completes the proof.
] <p10-cre-proof-riemann-roch>

#corollary("Degree of principal and canonical divisors and vanishing of first cohomology")[
  On a smooth projective connected curve $C$ of genus $g$ over $k = overline(k)$:
  + For every $f in K(C)^times$, $deg(op("div")(f)) = 0$ (since $cal(O)_C (op("div")(f)) tilde.equiv cal(O)_C$ implies $chi(cal(O)_C) + deg(op("div")(f)) = chi(cal(O)_C)$).
  + Setting $D = K_C$ in @p10-cre-thm-riemann-roch gives $g - 1 = deg(K_C) + 1 - g$, hence $deg(K_C) = 2g - 2$.
  + If $deg(D) < 0$, then $h^0 (D) = 0$; consequently, if $deg(D) > 2g - 2$, then $h^1 (D) = h^0 (K_C - D) = 0$ and $h^0 (D) = deg(D) + 1 - g$.
] <p10-cre-cor-deg-canonical>

#theorem("Riemann--Hurwitz formula")[
  Let $f : C -> C'$ be a finite separable morphism of smooth projective connected curves of genera $g$ and $g'$ over an algebraically closed field $k$, with ramification index $e_P := v_P (f^* u)$ at each $P in C(k)$ (where $u$ is a uniformizer at $f(P)$). If $f$ is *tamely ramified* (that is, $op("char")(k) divides.not e_P$ for every $P in C(k)$), then
  $ 2g - 2 = (deg f)(2g' - 2) + sum_(P in C(k)) (e_P - 1). $
  In general (allowing wild ramification), the same formula holds with $e_P - 1$ replaced by $op("length")_(cal(O)_(C, P)) (Omega_(C / C')^1)_P >= e_P - 1$.
] <p10-cre-thm-riemann-hurwitz>

#proof[
  Consider the fundamental exact sequence of K#("\u{00E4}")hler differentials $f^* Omega_(C' / k)^1 -> Omega_(C / k)^1 -> Omega_(C / C')^1 -> 0$. Because $f$ is separable, the finite extension $K(C) / K(C')$ is separable, so the generic stalk $(Omega_(C / C')^1)_eta = Omega_(K(C) / K(C'))^1$ vanishes. Hence the map $f^* Omega_(C' / k)^1 -> Omega_(C / k)^1$ between invertible sheaves is an isomorphism at the generic point $eta$; since $f^* Omega_(C' / k)^1$ is torsion-free, the map is injective, yielding a short exact sequence
  $ 0 -> f^* Omega_(C' / k)^1 -> Omega_(C / k)^1 -> Omega_(C / C')^1 -> 0, $
  where $Omega_(C / C')^1$ is a torsion coherent sheaf supported on the finite ramification locus. At $P in C(k)$ mapping to $Q = f(P)$, choose uniformizers $t in cal(O)_(C, P)$ and $u in cal(O)_(C', Q)$, so $f^* u = v t^(e_P)$ with $v in cal(O)_(C, P)^times$. Differentiating gives
  $ dif(f^* u) = (e_P v t^(e_P - 1) + t^(e_P) (dif v) / (dif t)) dif t. $
  When $op("char")(k) divides.not e_P$, the factor $e_P v + t (dif v) / (dif t)$ is a unit in $cal(O)_(C, P)$, so $(Omega_(C / C')^1)_P tilde.equiv cal(O)_(C, P) / (t^(e_P - 1))$ has length $e_P - 1$ (and in general has length $r_P >= e_P - 1$, equal to the valuation of the coefficient of $dif t$). Defining the ramification divisor $R := sum_(P in C(k)) op("length")_(cal(O)_(C, P)) (Omega_(C / C')^1)_P [P]$, the short exact sequence above identifies $Omega_(C / k)^1 tilde.equiv f^* Omega_(C' / k)^1 times.o cal(O)_C (R)$, i.e., $K_C tilde.op f^* K_(C') + R$. Taking degrees and using $deg(f^* D') = (deg f) deg(D')$ together with @p10-cre-cor-deg-canonical (2) yields $2g - 2 = (deg f)(2g' - 2) + deg(R)$.
] <p10-cre-proof-riemann-hurwitz>

== Intersection Theory, Chow Rings, and Hirzebruch--Riemann--Roch <p10-cre-sec-intersection-hrr>

Generalizing Riemann--Roch from curves to smooth projective varieties of arbitrary dimension requires replacing divisor degrees by an intersection ring of algebraic cycles and replacing $deg(K_C)$ by characteristic classes of the tangent bundle (#part-ref(<p5-note-k-cobordism-diff>, [Part V Extended Note 6])).

#definition("Algebraic cycles, rational equivalence, and the Chow ring")[
  Let $X$ be a finite-type scheme over a field $k$.
  + The group of *$k$-dimensional algebraic cycles* $Z_k (X)$ is the free abelian group on the $k$-dimensional integral closed subschemes $V subset.eq X$.
  + For a $(k + 1)$-dimensional integral closed subscheme $W subset.eq X$ and $f in K(W)^times$, define the cycle
    $ op("div")(f) := sum_(V subset.eq W) op("ord")_V (f) [V] in Z_k (X), $
    summed over codimension-$1$ integral subschemes $V subset.eq W$, where $op("ord")_V (a / b) := op("length")_(cal(O)_(W, V))(cal(O)_(W, V) / (a)) - op("length")_(cal(O)_(W, V))(cal(O)_(W, V) / (b))$. Let $op("Rat")_k (X) subset.eq Z_k (X)$ be the subgroup generated by all $op("div")(f)$. The *$k$-th Chow group* is $A_k (X) := Z_k (X) / op("Rat")_k (X)$.
  + When $X$ is smooth and quasi-projective of pure dimension $n$, index by codimension $A^p (X) := A_(n - p)(X)$. Moving cycles into proper intersection position (or via Fulton's refined Gysin pullback along the diagonal via deformation to the normal cone) equips $A^* (X) := plus.o.big_(p = 0)^n A^p (X)$ with a commutative graded *intersection product* $alpha dot.c beta in A^(p + q)(X)$ (with unit $[X] in A^0 (X)$). Proper morphisms $f : X -> Y$ induce covariant pushforwards $f_* : A_k (X) -> A_k (Y)$, morphisms between smooth varieties induce ring pullbacks $f^* : A^* (Y) -> A^* (X)$, and these satisfy the *projection formula* $f_* (alpha dot.c f^* beta) = f_* (alpha) dot.c beta$. When $X$ is proper over $k$, the *degree map* $integral_X : A_0 (X) -> ZZ$ sends $sum n_P [P] |-> sum n_P [k(P) : k]$ (and vanishes on $A_k (X)$ for $k > 0$).
] <p10-cre-def-chow-ring>

#theorem("Chow ring of projective space and B\u{00E9}zout's theorem")[
  + Let $H := c_1 (cal(O)_(PP_k^n)(1)) in A^1 (PP_k^n)$ (the hyperplane class $[PP^(n - 1)]$ for $n >= 1$, and $0$ for $n = 0$). Then there is a graded ring isomorphism
    $ A^* (PP_k^n) tilde.equiv ZZ[H] / (H^(n + 1)), $
    with $H^c = [PP^(n - c)]$ for $0 <= c <= n$ and $integral_(PP^n) H^n = 1$.
  + *(B#("\u{00E9}")zout's theorem)* Let $V_1, ..., V_r subset.eq PP_k^n$ be closed subvarieties of codimensions $c_1, ..., c_r$ with $sum_(j = 1)^r c_j = n$ intersecting properly (in finitely many points). Define $deg(V_j) in ZZ_(> 0)$ by $[V_j] = deg(V_j) H^(c_j)$ in $A^(c_j)(PP_k^n)$. Then
    $ sum_(P in inter.big_(j = 1)^r V_j) i(P; V_1, ..., V_r) dot.c [k(P) : k] = product_(j = 1)^r deg(V_j), $
    where $i(P; V_1, ..., V_r) >= 1$ is the local intersection multiplicity (equal to $1$ whenever $V_1, ..., V_r$ meet transversely at $P$).
] <p10-cre-thm-bezout>

#proof[
  *(1)* For any closed subscheme $Z subset.eq X$ with open complement $U = X without Z$, the *localization exact sequence* $A_k (Z) -> A_k (X) -> A_k (U) -> 0$ is exact, and *homotopy invariance* gives $A_k (AA_k^n) = ZZ dot.c [AA_k^n]$ for $k = n$ and $0$ for $k < n$. The base case $n = 0$ is $A^* (op("Spec") k) = ZZ = ZZ[H] / (H)$; for $n >= 1$, applying localization to $PP_k^(n - 1) subset.eq PP_k^n$ with complement $AA_k^n$ shows by induction on $n$ that $A^(c)(PP_k^n) = A_(n - c)(PP_k^n)$ is generated by the linear subspace class $[PP^(n - c)]$. Since a linear subspace $PP^(n - c)$ is the transverse intersection of $c$ hyperplanes, $[PP^(n - c)] = H^c$; in particular $H^n = [op("pt")]$ has degree $1$ and $H^(n + 1) = 0$ for dimension reasons. If $m H^c = 0$ for some $m in ZZ$ and $0 <= c <= n$, multiplying by $H^(n - c)$ and applying $integral_(PP^n)$ yields $m = integral_(PP^n) m H^n = 0$, so $A^* (PP_k^n) tilde.equiv ZZ[H] / (H^(n + 1))$.
  *(2)* In $A^n (PP_k^n)$, the product of the classes $[V_j] = deg(V_j) H^(c_j)$ equals $(product_(j = 1)^r deg(V_j)) H^n$. On the other hand, because the intersection is proper (zero-dimensional), the intersection cycle $[V_1] dot.c dots.c [V_r]$ is supported on $inter.big_(j = 1)^r V_j$ with coefficient $i(P; V_1, ..., V_r)$ at each $P$. Applying $integral_(PP^n)$ to both expressions yields B#("\u{00E9}")zout's formula.
] <p10-cre-proof-bezout>

#definition("Chern classes via Grothendieck's projective bundle formula")[
  Let $cal(E)$ be a locally free sheaf (vector bundle) of rank $r$ on a smooth quasi-projective variety $X$, and let $pi : PP(cal(E)) := op("Proj")_X (op("Sym")^bullet cal(E)) -> X$ be the projective bundle of rank-$1$ quotients, carrying the tautological surjection $pi^* cal(E) arrow.r.twohead cal(O)_(PP(cal(E)))(1)$ and hyperplane class $xi := c_1 (cal(O)_(PP(cal(E)))(1)) in A^1 (PP(cal(E)))$ (where for any line bundle $cal(L) tilde.equiv cal(O)_X (D)$, $c_1 (cal(L)) := [D] in A^1 (X)$).
  By *Grothendieck's projective bundle theorem*, $A^* (PP(cal(E)))$ is a free $A^* (X)$-module via $pi^*$ with basis $1, xi, ..., xi^(r - 1)$. The *Chern classes* $c_i (cal(E)) in A^i (X)$ ($0 <= i <= r$, with $c_0 (cal(E)) = 1$ and $c_i (cal(E)) = 0$ for $i > r$) are uniquely defined by the monic relation
  $ sum_(i = 0)^r (-1)^i pi^* (c_i (cal(E))) xi^(r - i) = 0 quad "in" A^r (PP(cal(E))). $
  The *total Chern class* is $c(cal(E)) := sum_(i = 0)^r c_i (cal(E)) in A^* (X)$. For $r = 1$, $PP(cal(L)) = X$ and $cal(O)(1) = cal(L)$, recovering $c_1 (cal(L)) = xi$.
] <p10-cre-def-chern-classes>

#proposition("Splitting principle and Whitney sum formula")[
  Let $X$ be a smooth quasi-projective variety.
  + *(Splitting principle)* For every locally free sheaf $cal(E)$ of rank $r$ on $X$, there exists a flat projective morphism $f : Y -> X$ such that $f^* : A^* (X) -> A^* (Y)$ is injective and $f^* cal(E)$ admits a filtration $0 = cal(E)_0 subset.eq cal(E)_1 subset.eq dots.c subset.eq cal(E)_r = f^* cal(E)$ whose successive quotients $cal(L)_j := cal(E)_j / cal(E)_(j - 1)$ are line bundles.
  + *(Whitney sum formula)* For any short exact sequence $0 -> cal(E)' -> cal(E) -> cal(E)'' -> 0$ of locally free sheaves on $X$, $c(cal(E)) = c(cal(E)') dot.c c(cal(E)'')$ in $A^* (X)$. In particular, if $f^* cal(E)$ splits into line-bundle quotients $cal(L)_1, ..., cal(L)_r$ with *Chern roots* $alpha_j := c_1 (cal(L)_j)$, then $f^* c(cal(E)) = product_(j = 1)^r (1 + alpha_j)$.
] <p10-cre-prop-splitting-whitney>

#proof[
  *(1)* By the projective bundle theorem, $pi^* : A^* (X) -> A^* (PP(cal(E)))$ is split-injective (as $1$ belongs to an $A^* (X)$-basis), and the tautological surjection $pi^* cal(E) arrow.r.twohead cal(O)(1)$ has locally free kernel $cal(K)$ of rank $r - 1$. Iterating the construction on $cal(K)$ by induction on $r$ yields the flag bundle $f : Y = op("Fl")(cal(E)) -> X$ with injective $f^*$ and a full filtration of $f^* cal(E)$ by line-bundle quotients.
  *(2)* First suppose $0 -> cal(L) -> cal(E) -> cal(E)_1 -> 0$ is exact with $cal(L)$ a line bundle and $op("rk")(cal(E)_1) = r - 1$. The quotient $cal(E) arrow.r.twohead cal(E)_1$ induces a closed immersion $j : PP(cal(E)_1) arrow.r.hook PP(cal(E))$ over $X$ with $j^* cal(O)_(PP(cal(E)))(1) = cal(O)_(PP(cal(E)_1))(1)$. Locally, $PP(cal(E)_1)$ is cut out inside $PP(cal(E))$ by the vanishing of the composite $pi^* cal(L) -> pi^* cal(E) arrow.r.twohead cal(O)_(PP(cal(E)))(1)$, i.e., a section of $pi^* cal(L)^or times.o cal(O)_(PP(cal(E)))(1)$. Hence $j_* (1) = [PP(cal(E)_1)] = xi - pi^* c_1 (cal(L))$ in $A^1 (PP(cal(E)))$. Set $P(xi) := sum_(i = 0)^(r - 1) (-1)^i pi^* (c_i (cal(E)_1)) xi^(r - 1 - i) in A^(r - 1)(PP(cal(E)))$. By definition of $c(cal(E)_1)$, $j^* P(xi) = 0$, so the projection formula gives
  $ 0 = j_* (j^* P(xi)) = j_* (1) dot.c P(xi) = (xi - pi^* c_1 (cal(L))) dot.c sum_(i = 0)^(r - 1) (-1)^i pi^* (c_i (cal(E)_1)) xi^(r - 1 - i). $
  This is a monic degree-$r$ polynomial in $xi$ whose coefficients are those of $(1 + c_1 (cal(L))) c(cal(E)_1)$; by uniqueness of the Grothendieck relation, $c(cal(E)) = (1 + c_1 (cal(L))) c(cal(E)_1)$.
  For a general exact sequence $0 -> cal(E)' -> cal(E) -> cal(E)'' -> 0$, apply (1) twice to obtain a morphism $f : Y -> X$ with $f^*$ injective such that both $f^* cal(E)'$ and $f^* cal(E)''$ admit line-bundle filtrations (which combine into a filtration of $f^* cal(E)$). Iterating the rank-$1$ step yields $f^* c(cal(E)) = product_(j = 1)^(r') (1 + alpha'_j) product_(k = 1)^(r'') (1 + alpha''_k) = f^* (c(cal(E)') c(cal(E)''))$, and injectivity of $f^*$ gives $c(cal(E)) = c(cal(E)') c(cal(E)'')$.
] <p10-cre-proof-splitting-whitney>

#definition("Chern character and Todd class")[
  Let $A^* (X)_(QQ) := A^* (X) times.o_ZZ QQ$, and write $alpha_1, ..., alpha_r$ for the formal Chern roots of a rank-$r$ vector bundle $cal(E)$ on $X$ (realized via @p10-cre-prop-splitting-whitney as $alpha_j = c_1 (cal(L)_j)$ on a splitting flag bundle, so $c_i (cal(E)) = e_i (alpha_1, ..., alpha_r)$ are the elementary symmetric polynomials in $alpha_j$, and every symmetric power series in $alpha_1, ..., alpha_r$ is canonically a polynomial in $c_1 (cal(E)), ..., c_r (cal(E))$).
  + The *Chern character* is the symmetric power series
    $ op("ch")(cal(E)) := sum_(j = 1)^r e^(alpha_j) = op("rk")(cal(E)) + c_1 (cal(E)) + 1 / 2 (c_1 (cal(E))^2 - 2 c_2 (cal(E))) + 1 / 6 (c_1^3 - 3 c_1 c_2 + 3 c_3) + dots.c in A^* (X)_(QQ). $
    It is additive on short exact sequences and multiplicative on tensor products ($op("ch")(cal(E) times.o cal(F)) = op("ch")(cal(E)) dot.c op("ch")(cal(F))$), hence defines a ring homomorphism $op("ch") : K_0 (X) -> A^* (X)_(QQ)$ from the Grothendieck ring of vector bundles (equivalently coherent sheaves on smooth $X$).
  + The *Todd class* is the multiplicative characteristic class
    $ op("td")(cal(E)) := product_(j = 1)^r (alpha_j) / (1 - e^(-alpha_j)) = 1 + 1 / 2 c_1 (cal(E)) + 1 / 12 (c_1 (cal(E))^2 + c_2 (cal(E))) + 1 / 24 c_1 (cal(E)) c_2 (cal(E)) + dots.c in A^* (X)_(QQ), $
    satisfying $op("td")(cal(E)) = op("td")(cal(E)') dot.c op("td")(cal(E)'')$ on short exact sequences.
] <p10-cre-def-ch-td>

#theorem("Hirzebruch--Riemann--Roch and Grothendieck--Riemann--Roch")[
  + *(Hirzebruch--Riemann--Roch, HRR)* Let $X$ be a smooth projective variety of dimension $n$ over a field $k$ with tangent bundle $T_X := (Omega_(X / k)^1)^or$, and let $cal(E)$ be a locally free (or coherent) sheaf on $X$. Then
    $ chi(X, cal(E)) := sum_(i = 0)^n (-1)^i dim_k H^i (X, cal(E)) = integral_X op("ch")(cal(E)) dot.c op("td")(T_X). $
  + *(Grothendieck--Riemann--Roch, GRR)* Let $f : X -> Y$ be a proper morphism between smooth quasi-projective varieties over $k$, and define $f_! : K_0 (X) -> K_0 (Y)$ by $f_! ([cal(F)]) := sum_(i >= 0) (-1)^i [R^i f_* cal(F)]$. Then for every $alpha in K_0 (X)$,
    $ op("ch")(f_! (alpha)) dot.c op("td")(T_Y) = f_* (op("ch")(alpha) dot.c op("td")(T_X)) quad "in" A^* (Y)_(QQ). $
    Setting $Y = op("Spec") k$ recovers HRR.
] <p10-cre-thm-hrr-grr>

#proof-sketch[
  Grothendieck's proof establishes GRR by functoriality under composition: if GRR holds for $f : X -> Y$ and $g : Y -> Z$, then $(g compose f)_! = g_! compose f_!$ (via the Leray spectral sequence for $R^p g_* R^q f_*$) and $(g compose f)_* = g_* compose f_*$ imply GRR for $g compose f$. Every projective morphism $f : X -> Y$ factors as a closed immersion $i : X arrow.r.hook Y times PP^N$ followed by the projection $p : Y times PP^N -> Y$, reducing GRR to two canonical geometries:
  + *Projection $p : Y times PP^N -> Y$.* Since $K_0 (Y times PP^N)$ is generated over $K_0 (Y)$ by $[cal(O)_(PP^N)(m)]$ ($0 <= m <= N$) and $op("td")(T_(Y times PP^N)) = p^* op("td")(T_Y) dot.c op("td")(T_(PP^N))$, the projection formula reduces this case to $Y = op("Spec") k$ and $cal(E) = cal(O)_(PP^N)(m)$. Using the Euler sequence $c(T_(PP^N)) = (1 + H)^(N + 1)$, one computes
    $ integral_(PP^N) e^(m H) ((H) / (1 - e^(-H)))^(N + 1) = op("Res")_(H = 0) (e^(m H) dif H) / ((1 - e^(-H))^(N + 1)) = op("Res")_(u = 0) (dif u) / (u^(N + 1) (1 - u)^(m + 1)) = binom(m + N, N) = chi(PP^N, cal(O)(m)), $
    where $u = 1 - e^(-H)$ (so $1 - u = e^(-H)$ and $dif u = e^(-H) dif H$).
  + *Closed immersion $i : X arrow.r.hook Z$ of codimension $r$ with normal bundle $cal(N) = cal(N)_(X / Z)$.* By Fulton--MacPherson *deformation to the normal cone*, the identity reduces to the zero section $i : X arrow.r.hook Z' := PP(cal(N)^or plus.o cal(O)_X)$ (under our quotient convention for projective bundles, $Z'$ compactifies $op("Spec")_X (op("Sym")^bullet cal(N)^or)$ and has $i^* cal(O)_(Z')(1) tilde.equiv cal(O)_X$ and normal bundle $cal(N)$). Let $pi : Z' -> X$ be the projection; the composite $pi^* cal(N)^or arrow.r.hook pi^* (cal(N)^or plus.o cal(O)_X) arrow.r.twohead cal(O)_(Z')(1)$ defines a regular section of the rank-$r$ bundle $cal(V) := pi^* cal(N) times.o cal(O)_(Z')(1)$ whose zero scheme is $i(X)$ (with $i^* cal(V) tilde.equiv cal(N)$ and $c_r (cal(V)) = i_* (1)$). The Koszul resolution of $i_* cal(O)_X$ gives $i_! (alpha) = pi^* alpha dot.c sum_(j = 0)^r (-1)^j [and.big^j cal(V)^or]$ in $K_0 (Z')$ for any $alpha in K_0 (X)$. Writing $gamma_1, ..., gamma_r$ for the Chern roots of $cal(V)$, we have $op("ch")(sum_(j = 0)^r (-1)^j [and.big^j cal(V)^or]) = product_(j = 1)^r (1 - e^(-gamma_j)) = c_r (cal(V)) dot.c op("td")(cal(V))^(-1) = i_* (1) dot.c op("td")(cal(V))^(-1)$. Multiplying by $op("td")(T_(Z'))$ and applying the projection formula together with $0 -> T_X -> i^* T_(Z') -> cal(N) -> 0$ (whence $i^* op("td")(T_(Z')) dot.c op("td")(cal(N))^(-1) = op("td")(T_X)$) yields $op("ch")(i_! (alpha)) dot.c op("td")(T_(Z')) = i_* (op("ch")(alpha) dot.c op("td")(T_X))$.
] <p10-cre-proof-hrr-grr>

#remark("Low-dimensional specializations and comparison with index theory")[
  For a smooth projective geometrically connected curve $C$ over $k$ ($n = 1$), $c_1 (T_C) = -K_C$ has degree $2 - 2g$, so HRR evaluates to $chi(C, cal(O)_C (D)) = integral_C (1 + [D])(1 + 1 / 2 c_1 (T_C)) = deg(D) + 1 - g$, recovering @p10-cre-thm-riemann-roch (over a general base field without geometric connectedness, $1 - g$ is replaced by $h^0 (cal(O)_C) - g$). For a smooth projective surface $S$ ($n = 2$), HRR for $cal(E) = cal(O)_S$ gives *Noether's formula* $chi(cal(O)_S) = 1 / 12 integral_S (c_1 (T_S)^2 + c_2 (T_S)) = 1 / 12 integral_S (K_S^2 + c_2 (T_S))$, and for a divisor $D$ gives $chi(cal(O)_S (D)) = chi(cal(O)_S) + 1 / 2 integral_S D dot.c (D - K_S)$. Over $k = CC$, HRR is the holomorphic Dolbeault case of the Atiyah--Singer index theorem (#part-ref(<p9-note-index-hodge-ym>, [Part IX Extended Note 7]), #part-ref(<dg-ch07>, [Part IX Chapter 7])).
] <p10-cre-rem-hrr-low-dim>

== #("\u{00C9}")tale Cohomology and the Weil Conjectures <p10-cre-sec-etale-weil>

Andr#("\u{00E9}") Weil observed in 1949 that the zeta functions of smooth projective varieties over finite fields behave as if varieties in characteristic $p$ possessed a topological cohomology theory with coefficients in a characteristic-$0$ field, obeying Poincar#("\u{00E9}") duality and the Lefschetz fixed-point formula. Zariski cohomology cannot play this role: on any irreducible variety $X$, every constant sheaf is flasque, so $H_("Zar")^i (X, ZZ) = 0$ for all $i > 0$. Grothendieck resolved this by replacing Zariski open subsets with #("\u{00E9}")tale morphisms (algebraic analogues of local homeomorphisms), building on the formalism of #("\u{00E9}")tale covers (#part-ref(<p10-note-galois>, [Part X Extended Note 2])).

#definition("Grothendieck topologies, sites, and the small \u{00E9}tale site")[
  + A *Grothendieck pretopology* (generating a Grothendieck topology of sieves $J$) on a category $cal(C)$ with fiber products assigns to each object $U in cal(C)$ a collection $op("Cov")(U)$ of *covering families* ${phi_i : U_i -> U}_(i in I)$ such that: (i) every isomorphism ${V -> U}$ is a covering; (ii) pullbacks of coverings along any $V -> U$ are coverings; and (iii) compositions of coverings ${U_(i j) -> U_i -> U}$ are coverings. The pair $(cal(C), J)$ is a *site*.
  + A presheaf $cal(F) : cal(C)^"op" -> op("Ab")$ is a *sheaf* on $(cal(C), J)$ if for every covering ${U_i -> U} in op("Cov")(U)$, the diagram
    $ 0 -> cal(F)(U) -> product_(i in I) cal(F)(U_i) -> product_(i, j in I) cal(F)(U_i times_U U_j) $
    is exact (where the second map is the difference of the two projection pullbacks).
  + A morphism of schemes $f : U -> X$ is *#("\u{00E9}")tale* if it is locally of finite presentation, flat (#part-ref(<ag-unit-tensor>, [Part X, Tensor Products and Flatness])), and unramified ($Omega_(U / X)^1 = 0$); equivalently, around every point $u in U$, $f$ is locally of the standard form $op("Spec")((A[t] / (g))_h) -> op("Spec") A$ with $g$ monic and $g' in (A[t] / (g))_h^times$.
  + The *small #("\u{00E9}")tale site* $X_("et")$ of a scheme $X$ has objects the #("\u{00E9}")tale morphisms $U -> X$, morphisms the $X$-morphisms between them (automatically #("\u{00E9}")tale), and covering families the jointly surjective families ${U_i -> U}$ of #("\u{00E9}")tale morphisms. The category $op("Ab")(X_("et"))$ of abelian sheaves on $X_("et")$ is a Grothendieck abelian category (hence has enough injectives), and the *#("\u{00E9}")tale cohomology groups* are the right derived functors
    $ H_("et")^i (X, cal(F)) := R^i Gamma(X, cal(F)). $
] <p10-cre-def-site-etale>

#definition("Geometric points, \u{00E9}tale stalks, and strict henselization")[
  A *geometric point* of $X$ is a morphism $overline(x) : op("Spec") Omega -> X$ where $Omega$ is a separably closed field. An *#("\u{00E9}")tale neighborhood* of $overline(x)$ is a pair $(U, overline(u))$ consisting of an #("\u{00E9}")tale morphism $U -> X$ and a lift $overline(u) : op("Spec") Omega -> U$ of $overline(x)$. These neighborhoods form a cofiltered category, and the *stalk* of $cal(F) in op("Ab")(X_("et"))$ at $overline(x)$ is the filtered colimit
  $ cal(F)_(overline(x)) := op("colim")_((U, overline(u))) cal(F)(U). $
  Evaluating on the structure sheaf $cal(O)_(X_("et"))(U) := cal(O)_U (U)$ (a sheaf by fpqc descent) produces the *strict henselization* $cal(O)_(X, overline(x))^"sh" := (cal(O)_(X_("et")))_(overline(x))$, a local ring extending $cal(O)_(X, x)$ whose residue field is the separable closure of $k(x)$ inside $Omega$ and which satisfies Hensel's lemma: every monic $g in cal(O)_(X, overline(x))^"sh" [t]$ having a simple root in the residue field lifts uniquely to a root in $cal(O)_(X, overline(x))^"sh"$.
] <p10-cre-def-stalks-sh>

#proposition("Exactness of geometric stalks and Galois cohomology at a point")[
  + For every geometric point $overline(x)$ of $X$, the stalk functor $cal(F) |-> cal(F)_(overline(x))$ is exact; moreover, a sequence $cal(F)' -> cal(F) -> cal(F)''$ in $op("Ab")(X_("et"))$ is exact if and only if $cal(F)'_(overline(x)) -> cal(F)_(overline(x)) -> cal(F)''_(overline(x))$ is exact for every geometric point $overline(x)$ of $X$.
  + Let $k$ be a field with separable closure $k_s$, absolute Galois group $G_k := op("Gal")(k_s / k)$, and geometric point $overline(x) : op("Spec") k_s -> op("Spec") k$. Then $cal(F) |-> cal(F)_(overline(x))$ defines an equivalence between $op("Ab")((op("Spec") k)_("et"))$ and the category of discrete continuous $G_k$-modules, inducing canonical isomorphisms
    $ H_("et")^i (op("Spec") k, cal(F)) tilde.equiv H_("cont")^i (G_k, cal(F)_(overline(x))) quad "for all" i >= 0. $
] <p10-cre-prop-etale-stalks>

#proof[
  *(1)* Filtered colimits in $op("Ab")$ are exact, and sheafification commutes with stalks because every #("\u{00E9}")tale cover of an #("\u{00E9}")tale neighborhood $(U, overline(u))$ contains an element whose image hits $overline(u)$ and therefore lifts to an #("\u{00E9}")tale neighborhood $(V, overline(v))$ (as $Omega$ is separably closed). Thus $cal(F) |-> cal(F)_(overline(x))$ is exact. Conversely, it suffices to show that $cal(F)_(overline(x)) = 0$ for all $overline(x)$ implies $cal(F) = 0$. Given $s in cal(F)(U)$, for every geometric point $overline(u)$ of $U$ there exists an #("\u{00E9}")tale neighborhood $V_(overline(u)) -> U$ on which $s|_(V_(overline(u))) = 0$. As $overline(u)$ varies over all points of $U$, the family ${V_(overline(u)) -> U}$ is a jointly surjective #("\u{00E9}")tale covering of $U$; by the sheaf axiom, $s = 0$.
  *(2)* Every #("\u{00E9}")tale $k$-scheme is a disjoint union of spectra of finite separable field extensions $L / k$ (#part-ref(<p10-note-galois>, [Part X Extended Note 2])). For a sheaf $cal(F)$ on $(op("Spec") k)_("et")$, the stalk $cal(F)_(overline(x)) = op("colim")_(L subset.eq k_s) cal(F)(op("Spec") L)$ (over finite separable $L / k$ inside $k_s$) carries a discrete continuous $G_k$-action; finite Galois descent $cal(F)(op("Spec") L) tilde.equiv cal(F)(op("Spec") M)^(op("Gal")(M / L))$ for finite Galois $M / L$ passes to the filtered colimit to give $cal(F)(op("Spec") L) tilde.equiv cal(F)_(overline(x))^(op("Gal")(k_s / L))$. Conversely, any discrete $G_k$-module $M$ defines a sheaf $op("Spec") L |-> M^(op("Gal")(k_s / L))$ with stalk $M$. Under this equivalence, $Gamma(op("Spec") k, cal(F)) = cal(F)_(overline(x))^(G_k)$, whose right derived functors are continuous Galois cohomology $H_("cont")^i (G_k, cal(F)_(overline(x)))$.
] <p10-cre-proof-etale-stalks>

#definition([$ell$-adic cohomology and the Kummer sequence])[
  Let $X$ be a finite-type scheme over a field $k$ with separable closure $overline(k)$, write $X_(overline(k)) := X times_(op("Spec") k) op("Spec") overline(k)$, and fix a prime $ell != op("char")(k)$.
  + Because $ell$ is invertible on $X$, the $ell^n$-th power map on $GG_m (U) = cal(O)_U (U)^times$ is #("\u{00E9}")tale-locally surjective (its derivative $ell^n t^(ell^n - 1)$ is a unit), giving the *Kummer short exact sequence* in $op("Ab")(X_("et"))$:
    $ 0 -> mu_(ell^n) -> GG_m ->^((dot.c)^(ell^n)) GG_m -> 0, $
    where $mu_(ell^n)(U) = {a in cal(O)_U (U)^times : a^(ell^n) = 1}$ (non-canonically isomorphic to $ZZ / ell^n ZZ$ over $overline(k)$).
  + The *$i$-th $ell$-adic cohomology groups* of $X_(overline(k))$ are defined by taking the inverse limit over torsion coefficients before tensoring with $QQ_ell$:
    $ H_("et")^i (X_(overline(k)), ZZ_ell) := limits(lim)_(arrow.l n) H_("et")^i (X_(overline(k)), ZZ / ell^n ZZ), quad H_("et")^i (X_(overline(k)), QQ_ell) := H_("et")^i (X_(overline(k)), ZZ_ell) times.o_(ZZ_ell) QQ_ell. $
    For smooth proper $X$, Grothendieck's finiteness theorem ensures that each $H_("et")^i (X_(overline(k)), QQ_ell)$ is a finite-dimensional $QQ_ell$-vector space, and functoriality equips it with a continuous representation of $op("Gal")(overline(k) / k)$. For a smooth projective curve $C$, the Kummer sequence and Hilbert's Theorem 90 ($H_("et")^1 (X, GG_m) tilde.equiv op("Pic")(X)$) identify $H_("et")^1 (C_(overline(k)), ZZ_ell (1)) tilde.equiv T_ell (op("Jac")(C))$ (the $ell$-adic Tate module; for an elliptic curve $E$, cf. #part-ref(<p10-note-elliptic-curves>, [Part X Extended Note 4])).
] <p10-cre-def-ladic>

#definition("Zeta function of a variety over a finite field")[
  Let $X$ be a separated scheme of finite type over the finite field $FF_q$ ($q = p^r$). Its *Hasse--Weil zeta function* is the formal power series
  $ Z(X, T) := exp(sum_(m = 1)^infinity (\# X(FF_(q^m))) / m T^m) = product_(x in |X|) (1 - T^(deg(x)))^(-1) in ZZ[[T]], $
  where $|X|$ is the set of closed points of $X$ and $deg(x) := [k(x) : FF_q]$.
] <p10-cre-def-zeta-function>

#theorem("Grothendieck--Lefschetz trace formula")[
  Let $X$ be a smooth projective variety of dimension $n$ over $FF_q$ ($q = p^r$), fix a prime $ell != p$, and let $op("Frob")_q : X_(overline(FF)_q) -> X_(overline(FF)_q)$ be the geometric Frobenius morphism (acting as $a |-> a^q$ on coordinates and as the identity on $overline(FF)_q$). Then for every integer $m >= 1$,
  $ \# X(FF_(q^m)) = sum_(i = 0)^(2n) (-1)^i op("Tr")((op("Frob")_q^*)^m | H_("et")^i (X_(overline(FF)_q), QQ_ell)). $
  (For a general separated finite-type $FF_q$-scheme $X$, the same identity holds with compactly supported cohomology $H_(c, "et")^i (X_(overline(FF)_q), QQ_ell)$.)
] <p10-cre-thm-grothendieck-lefschetz>

#theorem("The Weil conjectures (Dwork, Grothendieck, Deligne)")[
  Let $X$ be a smooth projective geometrically connected variety of dimension $n$ over $FF_q$ ($q = p^r$), and fix a prime $ell != p$. Set $P_i (T) := det(1 - T dot.c op("Frob")_q^* | H_("et")^i (X_(overline(FF)_q), QQ_ell))$.
  + *(Rationality)* $Z(X, T) in QQ(T)$ is a rational function of $T$, given explicitly by
    $ Z(X, T) = (P_1 (T) P_3 (T) dots.c P_(2n - 1)(T)) / (P_0 (T) P_2 (T) dots.c P_(2n)(T)). $
  + *(Functional equation)* Let $E := sum_(i = 0)^(2n) (-1)^i dim_(QQ_ell) H_("et")^i (X_(overline(FF)_q), QQ_ell)$ be the #("\u{00E9}")tale Euler characteristic (equal to the self-intersection degree $integral_(X times X) Delta_X dot.c Delta_X$). Then
    $ Z(X, 1 / (q^n T)) = plus.minus q^(n E / 2) T^E Z(X, T). $
  + *(Betti comparison)* If $X$ is the special fiber of a smooth projective scheme $cal(X) -> op("Spec") R$ over a discrete valuation ring $R$ with residue field $FF_q$ and embedding $R arrow.r.hook CC$, then $deg P_i (T) = dim_(QQ_ell) H_("et")^i (X_(overline(FF)_q), QQ_ell) = dim_QQ H_("sing")^i (cal(X)(CC), QQ) = b_i (cal(X)(CC))$.
  + *(Riemann hypothesis --- Deligne, 1974)* Each $P_i (T)$ lies in $ZZ[T]$ independently of $ell != p$, and every reciprocal root $alpha$ of $P_i (T)$ (i.e., every eigenvalue of $op("Frob")_q^*$ on $H_("et")^i (X_(overline(FF)_q), QQ_ell)$) is an algebraic integer satisfying
    $ |alpha| = q^(i / 2) $
    under every complex embedding $overline(QQ)_ell arrow.r.hook CC$.
] <p10-cre-thm-weil-conjectures>

#proof-sketch[
  *Derivation of (1) from @p10-cre-thm-grothendieck-lefschetz.* For any linear operator $A$ on a finite-dimensional vector space with eigenvalues $alpha_1, ..., alpha_d$, the formal power-series identity
  $ log det(1 - T A)^(-1) = -sum_(j = 1)^d log(1 - alpha_j T) = sum_(m = 1)^infinity (sum_(j = 1)^d alpha_j^m) T^m / m = sum_(m = 1)^infinity op("Tr")(A^m) T^m / m $
  gives $det(1 - T A)^(-1) = exp(sum_(m >= 1) op("Tr")(A^m) T^m / m)$. Applying this to $A = op("Frob")_q^*$ on $H_("et")^i (X_(overline(FF)_q), QQ_ell)$ and multiplying with exponents $(-1)^i$ converts @p10-cre-thm-grothendieck-lefschetz directly into $Z(X, T) = product_(i = 0)^(2n) P_i (T)^((-1)^(i + 1))$. Since $Z(X, T) in ZZ[[T]]$ is rational over $QQ_ell$, it lies in $QQ(T)$ (as the linear recurrence on its coefficients has a solution over $QQ$). (Dwork earlier gave an independent $p$-adic proof of rationality without #("\u{00E9}")tale cohomology.)
  *Derivation of (2) from #("\u{00E9}")tale Poincar#("\u{00E9}") duality.* Grothendieck's #("\u{00E9}")tale Poincar#("\u{00E9}") duality theorem supplies a canonical $op("Frob")_q$-equivariant perfect pairing
  $ H_("et")^i (X_(overline(FF)_q), QQ_ell) times H_("et")^(2n - i)(X_(overline(FF)_q), QQ_ell) -> H_("et")^(2n)(X_(overline(FF)_q), QQ_ell) tilde.equiv QQ_ell (-n), $
  where $op("Frob")_q^*$ acts on $QQ_ell (-n)$ as multiplication by $q^n$. Hence the eigenvalues of $op("Frob")_q^*$ on $H^(2n - i)$ are precisely $q^n / alpha$ as $alpha$ runs over the $b_i$ eigenvalues on $H^i$. Direct algebra gives
  $ P_(2n - i)(1 / (q^n T)) = product_(j = 1)^(b_i) (1 - 1 / (alpha_j T)) = (-1)^(b_i) (product_(j = 1)^(b_i) alpha_j)^(-1) T^(-b_i) P_i (T). $
  Taking the alternating product over $i = 0, ..., 2n$ pairs $i$ with $2n - i$, multiplying $alpha_j$ by $q^n / alpha_j = q^n$ (and in middle degree $n$ giving $det(op("Frob")_q^* | H^n) = plus.minus q^(n b_n / 2)$), which produces $Z(X, 1 / (q^n T)) = plus.minus q^(n E / 2) T^E Z(X, T)$.
  *Landmark inputs for (3) and (4).* Part (3) combines Grothendieck's *smooth and proper base change theorems* (identifying $H_("et")^i (X_(overline(FF)_q), ZZ / ell^m ZZ) tilde.equiv H_("et")^i (cal(X)_CC, ZZ / ell^m ZZ)$) with Artin's *comparison theorem* ($H_("et")^i (cal(X)_CC, ZZ / ell^m ZZ) tilde.equiv H_("sing")^i (cal(X)(CC), ZZ / ell^m ZZ)$). Part (4) is Deligne's theorem (*La conjecture de Weil I*, 1974): blowing up the base locus of a Lefschetz pencil yields a fibration $tilde(X) -> PP^1$ whose smooth fibers are hyperplane sections, where the Kazhdan--Margulis theorem yields big monodromy on the nondegenerate vanishing-cycle quotient of the middle-cohomology local system. Using positivity of $L$-functions of even tensor powers of this monodromy local system, Deligne first bounds the Frobenius eigenvalues in the middle degree of even-dimensional varieties within $plus.minus 1 / 2$ of the target $q$-exponent ($q^((i - 1) / 2) <= |alpha| <= q^((i + 1) / 2)$), then applies this bound to high even powers $X^(2m)$ via the K#("\u{00FC}")nneth formula and takes $(2m)$-th roots as $m -> infinity$ to obtain $|alpha| <= q^(i / 2)$; Poincar#("\u{00E9}") duality then forces $|q^n / alpha| <= q^((2n - i) / 2)$, hence $|alpha| = q^(i / 2)$. Purity separates the reciprocal roots of the even- and odd-degree factors by absolute value $q^(i / 2)$, preventing cancellation; by Fatou's lemma for rational power series in $ZZ[[T]]$, the coprime normalized numerator and denominator of $Z(X, T)$ lie in $ZZ[T]$ independently of $ell$, and separating their roots by $|alpha| = q^(i / 2)$ recovers each $P_i (T) in ZZ[T]$ independently of $ell$.
] <p10-cre-proof-weil-conjectures>

#key-idea[
  Cohomology provides a unified engine across algebraic geometry and arithmetic: *flasque resolutions and #("\u{010C}")ech--Leray comparison* (@p10-cre-thm-serre-affine, @p10-cre-thm-leray-cech) make Zariski cohomology computable and prove Serre's finiteness and vanishing (@p10-cre-thm-serre-proj); *Serre duality* (@p10-cre-thm-serre-duality) turns Euler characteristics into Riemann--Roch and Riemann--Hurwitz on curves (@p10-cre-thm-riemann-roch, @p10-cre-thm-riemann-hurwitz); *Chow rings, Chern classes, and Todd classes* (@p10-cre-prop-splitting-whitney, @p10-cre-thm-hrr-grr) lift Riemann--Roch to all smooth varieties and proper morphisms; and replacing Zariski opens by the *small #("\u{00E9}")tale site* (@p10-cre-def-site-etale, @p10-cre-def-ladic) delivers a Weil cohomology theory in characteristic $p$ whose Frobenius traces govern point counts and zeta functions (@p10-cre-thm-grothendieck-lefschetz, @p10-cre-thm-weil-conjectures).
] <p10-cre-key-synthesis>

#reference-note[
  See Hartshorne, *Algebraic Geometry* (Springer, 1977), Chapters III--IV and Appendices A and C, and Vakil, *The Rising Sea: Foundations of Algebraic Geometry* (Princeton, 2025) for sheaf cohomology, Serre duality, and Riemann--Roch; Fulton, *Intersection Theory* (2nd ed., Springer, 1998) for Chow rings, Chern classes, deformation to the normal cone, and Grothendieck--Riemann--Roch; Milne, *#("\u{00C9}")tale Cohomology* (Princeton, 1980) and *Lectures on #("\u{00C9}")tale Cohomology* for #("\u{00E9}")tale sites, strict henselization, and $ell$-adic cohomology; Deligne, *La conjecture de Weil: I*, Publ. Math. IH#("\u{00C9}")S 43 (1974), 273--307 for the proof of the Riemann hypothesis over finite fields; and the Stacks Project (Tags 01DW, 02O3, 03P2) for general non-Noetherian foundations.
] <p10-cre-ref-sources>

== Exercises <p10-cre-sec-exercises>

#exercise("Cohomology and genus of a smooth plane curve")[
  Let $C subset.eq PP_k^2$ be a smooth projective curve defined by a homogeneous polynomial $F(x_0, x_1, x_2) = 0$ of degree $d >= 1$ over an algebraically closed field $k$.
  + Using the short exact sequence $0 -> cal(O)_(PP^2)(-d) ->^(dot.c F) cal(O)_(PP^2) -> cal(O)_C -> 0$ and @p10-cre-thm-serre-proj (1), compute $h^0 (C, cal(O)_C)$ and $g = h^1 (C, cal(O)_C)$ to prove the *degree--genus formula* $g = (d - 1)(d - 2) / 2$.
  + Using the adjunction formula $omega_C tilde.equiv omega_(PP^2)|_C times.o cal(O)_C (d) tilde.equiv cal(O)_C (d - 3)$, verify directly that $deg(omega_C) = d(d - 3) = 2g - 2$ and $h^0 (C, omega_C) = binom(d - 1, 2) = g$.
] <p10-cre-exer-plane-curve-genus>

#exercise("Hyperelliptic curves via Riemann--Hurwitz and Riemann--Roch")[
  Let $k = overline(k)$ with $op("char")(k) != 2$, and let $C$ be the smooth projective curve completing the affine plane curve $y^2 = f(x)$, where $f in k[x]$ is separable of degree $2g + 1$ or $2g + 2$ ($g >= 1$).
  + Analyze the ramification of the degree-$2$ morphism $x : C -> PP_k^1$ (paying careful attention to the fiber over $infinity in PP_k^1$ in both parity cases) and use @p10-cre-thm-riemann-hurwitz to prove that $C$ has genus $g$.
  + Let $D := x^* ([infinity])$ (so $deg(D) = 2$ and $h^0 (D) >= 2$). Prove first that $h^0 (D) = 2$ (if $h^0 (D) >= 3$, subtracting any point $P in C(k)$ would give $h^0 (D - P) >= 2$ and hence a degree-$1$ isomorphism $C -> PP_k^1$, contradicting $g >= 1$). Then use @p10-cre-thm-riemann-roch to show that for $g >= 2$, $h^0 (K_C - D) = g - 1$, and deduce that the canonical linear system $|K_C|$ fails to separate the two points in any unramified fiber of $x : C -> PP_k^1$ (so $K_C$ is not very ample).
] <p10-cre-exer-hyperelliptic-rh>

#exercise("Chern classes, Todd class, and Hirzebruch--Riemann--Roch on projective space")[
  + Applying the Whitney sum formula (@p10-cre-prop-splitting-whitney) to the Euler exact sequence $0 -> cal(O)_(PP^n) -> cal(O)_(PP^n)(1)^(plus.o (n + 1)) -> T_(PP^n) -> 0$, prove that $c(T_(PP^n)) = (1 + H)^(n + 1)$ in $A^* (PP_k^n)$.
  + Expand $op("td")(T_(PP^2)) = ((H) / (1 - e^(-H)))^3$ through degree $2$ to obtain $op("td")(T_(PP^2)) = 1 + 3 / 2 H + H^2$.
  + Verify @p10-cre-thm-hrr-grr directly for $cal(E) = cal(O)_(PP^2)(m)$ by computing $integral_(PP^2) op("ch")(cal(O)_(PP^2)(m)) dot.c op("td")(T_(PP^2))$ and matching it against $chi(PP^2, cal(O)(m)) = (m + 1)(m + 2) / 2$ from @p10-cre-thm-serre-proj.
] <p10-cre-exer-chern-todd-pn>

#exercise("Zeta functions of projective space and elliptic curves over finite fields")[
  + Count $\# PP^n (FF_(q^m)) = sum_(j = 0)^n q^(m j)$ directly and show that $Z(PP_(FF_q)^n, T) = product_(j = 0)^n (1 - q^j T)^(-1)$. Match each factor with $H_("et")^(2j)(PP_(overline(FF)_q)^n, QQ_ell) tilde.equiv QQ_ell (-j)$ (and $H_("et")^(2j + 1) = 0$) via @p10-cre-thm-weil-conjectures, and verify the functional equation explicitly.
  + Let $E$ be an elliptic curve over $FF_q$ with $a_q := q + 1 - \# E(FF_q)$. Using $dim H_("et")^1 (E_(overline(FF)_q), QQ_ell) = 2$ and Poincar#("\u{00E9}") duality, prove that $Z(E, T) = (1 - a_q T + q T^2) / ((1 - T)(1 - q T))$ and show that Deligne's bound $|alpha| = q^(1 / 2)$ is equivalent to Hasse's bound $|\# E(FF_q) - (q + 1)| <= 2 sqrt(q)$ (#part-ref(<p10-note-elliptic-curves>, [Part X Extended Note 4])).
] <p10-cre-exer-zeta-pn-elliptic>

#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/template.typ": pdf-math-align, pdf-math-break
#import "/notes/common/tables.typ": data-table

= Szemer#("\u{00E9}")di Regularity, Quasirandomness, and Graph Limits <p12-note-graph-limits>

Core Chapters 4--8 study extremal graphs, random graph thresholds, and spectral expansion (@dm-e-chapter, @dm-rg-chapter, @dm-s-chapter). For *dense* graphs---those with $Theta(n^2)$ edges---a remarkable structural dichotomy emerges: *every* large dense graph can be decomposed into a bounded number of vertex classes between which almost all bipartite edge sets behave like Erd#("\u{0151}")s--R#("\u{00E9}")nyi random graphs (*Szemer#("\u{00E9}")di's regularity lemma*). Passing to the $n -> infinity$ limit turns dense graph sequences into measurable symmetric functions $W : [0, 1]^2 -> [0, 1]$ called *graphons*, unifying extremal graph theory with Lebesgue measure theory (#part-ref(<ra-u05>, [Part VI Chapter 5])) and additive combinatorics (@p12-note-additive-comb).

== $epsilon$-Regular Pairs and Szemer#("\u{00E9}")di's Regularity Lemma <p12-gl-sec-regularity>

#definition([Edge density, $epsilon$-regular pair, and partition energy])[
  Let $G = (V, E)$ be a nonempty finite simple graph and let $epsilon > 0$.
  + For nonempty subsets $X, Y subset.eq V$, set $e_G (X, Y) := sum_(x in X, y in Y) bold(1)_({x,y} in E)$ and $d(X, Y) := e_G (X, Y) slash (|X| |Y|)$. The sum is over ordered pairs; in particular $e_G (X, X) = 2 |E(G[X])|$.
  + A pair of disjoint nonempty sets $(X, Y)$ is *$epsilon$-regular* if for every $A subset.eq X$ with $|A| >= epsilon |X|$ and every $B subset.eq Y$ with $|B| >= epsilon |Y|$,
    $
      |d(A, B) - d(X, Y)| <= epsilon.
    $
  + For a vertex partition $cal(P) = {V_1, dots, V_k}$ of $V$, its *mean-square energy* (or *index*) is
    $
      q(cal(P)) := sum_(i, j = 1)^k (|V_i| |V_j|) / |V|^2 d(V_i, V_j)^2 in [0, 1].
    $
  + A partition $cal(P) = {V_1, dots, V_k}$ is *$epsilon$-regular* if $sum_((i, j) "irregular", i != j) |V_i| |V_j| <= epsilon |V|^2$. We can also apply the same pair test to each diagonal cell $(V_i,V_i)$ and ask for the weight bound on all ordered pairs, a stronger condition.
] <p12-gl-def-regularity>

#lemma("Energy monotonicity and increment under irregular refinement")[
  Let $G = (V, E)$ be a graph and $cal(P)$ a partition of $V$.
  + *(Monotonicity)* If $cal(Q)$ refines $cal(P)$, then $q(cal(Q)) >= q(cal(P))$.
  + *(Single-pair energy increment)* Suppose $X$ and $Y$ are parts of $cal(P)$ (possibly the same) and $(X, Y)$ is not $epsilon$-regular. Choose witnesses $A subset.eq X$, $B subset.eq Y$ with $|A| >= epsilon |X|$, $|B| >= epsilon |Y|$, and $|d(A, B) - d(X, Y)| > epsilon$. Any refinement that makes both $A$ and $B$ unions of parts increases the contribution of the cell $X times Y$ by at least $epsilon^4 |X| |Y| slash |V|^2$.
] <p12-gl-lem-energy-increment>

#proof[
  Interpret $q(cal(P)) = EE[f_cal(P)^2]$, where $f_cal(P) : V times V -> [0, 1]$ is the conditional expectation of the adjacency indicator $A_G (u, v)$ with respect to the product $sigma$-algebra $sigma(cal(P) times cal(P))$ under the uniform measure on $V times V$.
  + Because $f_cal(P) = EE[f_cal(Q) | sigma(cal(P) times cal(P))]$, orthogonality of conditional expectation (#part-ref(<ps-u1-unit>, [Part XI Chapter 1])) yields the exact variance decomposition
    $
      q(cal(Q)) - q(cal(P)) = EE[(f_cal(Q) - f_cal(P))^2] >= 0.
    $
  + On $A times B$ the average of $f_cal(Q)$ is $d(A, B)$ (the finer cells partition this rectangle), whereas $f_cal(P)$ is identically $d(X, Y)$ there. The same orthogonality holds on the cell $X times Y$, so its local energy increase is at least the contribution of $A times B$ to the squared difference. Jensen's inequality bounds this contribution below by the square of the average difference:
    $
      "local increase" #pdf-math-align >= (|A| |B|) / |V|^2 (d(A, B) - d(X, Y))^2 #pdf-math-break
      #pdf-math-align > (epsilon |X| dot epsilon |Y|) / |V|^2 dot epsilon^2 #pdf-math-break
      #pdf-math-align = epsilon^4 (|X| |Y|) / |V|^2.
    $
] <p12-gl-proof-energy-increment>

#theorem("Szemer\u{00E9}di's regularity lemma")[
  For every $epsilon > 0$, there exists an integer $M(epsilon) >= 1$ such that every nonempty finite graph $G$ admits an $epsilon$-regular partition $cal(P)$ into at most $M(epsilon)$ parts. Moreover, for each integer $m >= 1$ there is a bound $M(epsilon, m)$ such that every graph with at least $m$ vertices admits such a partition into between $m$ and $M(epsilon, m)$ parts with sizes differing by at most one. Both assertions hold even for the stronger condition that counts irregular diagonal cells.
] <p12-gl-thm-regularity>

#proof[
  Start with the trivial partition $cal(P)_0 = {V}$. At step $t$, if $cal(P)_t = {V_1, dots, V_k}$ meets the stronger regularity condition, halt. Otherwise choose one witness pair of subsets for each unordered irregular pair, including every irregular diagonal pair. Refine simultaneously by these witnesses. Each part is split by at most $k-1$ indicators from distinct other parts and two from its diagonal pair, so the refinement has at most $k dot 2^(k+1)$ parts. Both orders of a distinct pair receive the same increment, on disjoint cells of $V times V$. By @p12-gl-lem-energy-increment,
  $
    q(cal(P)_(t + 1)) - q(cal(P)_t) >= sum_((i, j) "irregular") epsilon^4 (|V_i| |V_j|) / |V|^2 > epsilon^5.
  $
  Since $0 <= q(cal(P)_t) <= 1$, the iteration terminates in at most $floor(epsilon^(-5))$ steps, producing an $epsilon$-regular partition of size bounded independently of $|V|$.

  For the equipartition assertion, use the standard equitable form of the regularity lemma, which bounds the number of irregular distinct pairs (not the diagonal pairs). For $0 < epsilon < 1$, apply it with tolerance $epsilon slash 16$ and at least $max(m, ceil(4 slash epsilon))$ parts. Even if its irregular-pair bound is counted on unordered pairs, the total ordered irregular weight off the diagonal is at most $2 (epsilon slash 16) k^2 (2 |V| slash k)^2 <= (epsilon slash 2) |V|^2$. The diagonal weight is at most $(2 slash k) |V|^2 <= (epsilon slash 2) |V|^2$. For the bounded range of smaller graphs not covered by the equitable form, use a singleton partition and enlarge the upper bound accordingly. For $epsilon >= 1$, any equipartition into $m$ parts is regular.
] <p12-gl-proof-regularity>

== Triangle Counting, Triangle Removal, and Quasirandom Graphs <p12-gl-sec-removal>

#theorem("Triangle counting lemma and triangle removal lemma")[
  + *(Triangle counting lemma)* Let $X, Y, Z$ be pairwise $epsilon$-regular disjoint vertex sets in $G$ with densities $d(X, Y), d(Y, Z), d(X, Z) >= 2 epsilon$. Then the number of triangles $(x, y, z) in X times Y times Z$ is at least
    $
      (1 - 2 epsilon)(d(X, Y) - epsilon)(d(Y, Z) - epsilon)(d(X, Z) - epsilon) |X| |Y| |Z|.
    $
  + *(Triangle removal lemma)* For every $delta > 0$, there exists $eta(delta) > 0$ such that any $n$-vertex graph $G$ containing at most $eta(delta) n^3$ triangles can be made triangle-free by deleting at most $delta n^2$ edges.
] <p12-gl-thm-removal>

#proof[
  For part (1), at most $epsilon |X|$ vertices $x in X$ have fewer than $(d(X, Y) - epsilon) |Y|$ neighbors in $Y$ (otherwise those bad vertices would form a subset $A subset.eq X$ of size $> epsilon |X|$ with $d(A, Y) < d(X, Y) - epsilon$, violating $epsilon$-regularity). Similarly at most $epsilon |X|$ vertices fail the $Z$-degree bound. Every remaining $x in X$ (at least $(1 - 2 epsilon) |X|$ vertices) has neighbor sets $N_Y (x) subset.eq Y$ and $N_Z (x) subset.eq Z$ of sizes $>= (d(X, Y) - epsilon) |Y| >= epsilon |Y|$ and $>= (d(X, Z) - epsilon) |Z| >= epsilon |Z|$. By $epsilon$-regularity of $(Y, Z)$, the number of edges between $N_Y (x)$ and $N_Z (x)$ is at least $(d(Y, Z) - epsilon) |N_Y (x)| |N_Z (x)|$. Summing over good $x in X$ gives the counting bound.
  For part (2) it suffices to take $0 < delta < 1$. Set $epsilon = delta slash 4$ and $m = ceil(4 slash delta)$. For $n >= m$ take an $epsilon$-regular equipartition into $m <= k <= M(epsilon, m)$ parts. Delete all edges (i) inside parts (at most $n^2 slash k$, since the largest part has size at most $2 n slash k$), (ii) between irregular pairs (at most $epsilon n^2$), and (iii) between pairs with density $< 2 epsilon$ (at most $2 epsilon n^2$). This removes at most $delta n^2$ edges. A surviving triangle lies in three distinct regular parts of densities at least $2 epsilon$. Each has size at least $floor(n slash k) >= n slash (2 k)$, so part (1) would give at least $(1 - 2 epsilon) epsilon^3 (n slash (2 k))^3$ triangles in $G$. Choose $eta(delta)$ smaller than both $(1 - 2 epsilon) epsilon^3 (2 M(epsilon, m))^(-3)$ and $m^(-3)$. The latter handles $n<m$, when the assumed triangle bound is less than $1$.
] <p12-gl-proof-removal>

#remark("From triangle removal to Roth's theorem")[
  Let $N$ be odd and $A subset.eq ZZ slash N ZZ$ have no nontrivial $3$-term progression. Take three disjoint copies $X,Y,Z$ of $ZZ slash N ZZ$. Put edges between $x,y$ when $y-x in A$, between $y,z$ when $z-y in A$, and between $x,z$ when $(z-x) slash 2 in A$. Since $2$ is invertible, triangles encode progressions with terms $y-x,(z-x) slash 2,z-y$. All are trivial and form the $N |A|$ edge-disjoint triangles $(x, x+a, x+2a)$, with $x in ZZ slash N ZZ$ and $a in A$. Since $N |A| <= N^2 = o(N^3)$, the removal lemma implies $|A| N = o(N^2)$, so $|A| = o(N)$. Embedding $[1,M]$ into an odd modulus $N > 2 M$ with $N = O(M)$ gives the qualitative form of Roth's theorem; the quantitative bound in @p12-ac-thm-roth is stronger.
] <p12-gl-rem-roth-from-removal>

#theorem("Chung\u{2013}Graham\u{2013}Wilson characterization of quasirandom graphs")[
  For a sequence of graphs $(G_n)$ with $|V(G_n)| = n -> infinity$ and fixed density $p in (0, 1)$, the following are equivalent:
  + *(All subgraph counts match $G(n, p)$)* For every fixed graph $F$, the homomorphism density satisfies $t(F, G_n) -> p^(|E(F)|)$;
  + *(Edges and $4$-cycles alone)* $t(K_2, G_n) -> p$ and $t(C_4, G_n) -> p^4$;
  + *(Uniform discrepancy)* For every $S, T subset.eq V(G_n)$, $|e_(G_n)(S, T) - p |S| |T|| = o(n^2)$;
  + *(Spectral gap)* The adjacency eigenvalues satisfy $lambda_1 = (p + o(1)) n$ and $max_(i >= 2) |lambda_i| = o(n)$.
] <p12-gl-thm-cgw>

== Graphons, Cut Distance, and Lov#("\u{00E1}")sz--Szegedy Compactness <p12-gl-sec-graphons>

A dense graph $G$ on $n$ vertices embeds into the unit square $[0, 1]^2$ as a ${0, 1}$-valued step function $W_G$ encoding its adjacency matrix on $n times n$ blocks. Taking limits produces *graphons*.

#definition("Graphon, homomorphism density, and cut norm")[
  + A *graphon* is a symmetric Lebesgue-measurable function $W : [0, 1]^2 -> [0, 1]$ ($W(x, y) = W(y, x)$).
  + For a finite simple graph $F = ([k], E(F))$, its *homomorphism density* in $W$ is
    $
      t(F, W) := integral_([0, 1]^k) product_((i, j) in E(F)) W(x_i, x_j) dif x_1 dots.c dif x_k.
    $
    For a finite graph $G$, $t(F, W_G) = |op("Hom")(F, G)| slash |V(G)|^(|V(F)|)$.
  + The *cut norm* of an integrable kernel $U : [0, 1]^2 -> RR$ is
    $
      ||U||_square := sup_(S, T subset.eq [0, 1] "meas.") |integral_(S times T) U(x, y) dif x dif y|,
    $
    and the *cut distance* between graphons $U, W$ is $delta_square (U, W) := inf_phi ||U - W^phi||_square$, where $phi$ ranges over measure-preserving bijections of $[0, 1]$ and $W^phi (x, y) = W(phi(x), phi(y))$.
] <p12-gl-def-graphon>

#theorem("Counting lemma for graphons and Lov\u{00E1}sz\u{2013}Szegedy compactness")[
  + *(Graphon counting lemma)* For any finite simple graph $F$ and any two graphons $U, W$,
    $
      |t(F, U) - t(F, W)| <= |E(F)| dot delta_square (U, W).
    $
  + *(Compactness and convergence equivalence)* The quotient space of graphons modulo $delta_square = 0$ is *compact* in the cut metric $delta_square$. A sequence $(G_n)$ of graphs is *left-convergent* (i.e. $lim_(n -> infinity) t(F, G_n)$ exists for every finite graph $F$) iff there exists a graphon $W$ such that $delta_square (W_(G_n), W) -> 0$, in which case $t(F, G_n) -> t(F, W)$ for all $F$.
] <p12-gl-thm-lovasz-szegedy>

#proof[
  We prove the counting lemma (1) by telescoping over the $m = |E(F)|$ edges $e_1, dots, e_m$ of $F$. Fix any measure-preserving bijection $phi$ and replace $W$ by $W^phi$. Then
  $
    #pdf-math-align t(F, U) - t(F, W) #pdf-math-break
    #pdf-math-align = sum_(r = 1)^m integral_([0, 1]^k) (product_(s < r) U(x_(e_s))) (U(x_(e_r)) - W(x_(e_r))) (product_(s > r) W(x_(e_s))) dif x.
  $
  For the $r$-th term with $e_r = (u, v)$, freeze all coordinates $x_w$ ($w != u, v$). Since $F$ is simple, every remaining factor outside $U-W$ depends on at most one of $x_u,x_v$. Absorbing the constant factors, the integral in $x_u,x_v$ has the form $integral_([0, 1]^2) a(x_u) b(x_v) (U(x_u, x_v) - W(x_u, x_v)) dif x_u dif x_v$ with $0 <= a,b <= 1$. Write each function as an average of indicators of its level sets. Fubini's theorem and the cut-norm definition bound the absolute value of the integral by $||U - W||_square$. Integrate over the frozen variables, sum the $m$ bounds, and take the infimum over $phi$ to prove (1).

  The Frieze--Kannan weak regularity lemma approximates every graphon within any fixed cut error by a step graphon with a bounded number of parts. Quantizing the part sizes and values gives a finite net modulo relabeling, hence total boundedness. For completeness, take a cut-Cauchy subsequence and relabel it successively so that consecutive cut norms of differences are summable. A weak-star subsequential limit in the unit ball of $L^infinity$ exists by Banach--Alaoglu and separability of $L^1$; it is again symmetric and $[0,1]$-valued almost everywhere. Rectangle integrals pass to this limit, so cut-norm lower semicontinuity and the Cauchy property give cut convergence. Total boundedness and completeness give compactness.

  Cut convergence implies left convergence by (1). Conversely, any two cut accumulation points of a left-convergent sequence have the same homomorphism densities. By inclusion--exclusion they give the same distributions of sampled labeled graphs of every size. The standard graphon sampling theorem (Lov#("\u{00E1}")sz--Szegedy) says that samples from a graphon converge to it in cut distance in probability. The triangle inequality applied to the identical sampling laws then forces the accumulation points to have cut distance zero. Compactness now implies convergence to that single cut class.
] <p12-gl-proof-lovasz-szegedy>

== Exercises <p12-gl-sec-exercises>

#exercise([Cut norm vs. $L^1$ norm and constant graphons])[
  Show that $||U||_square <= ||U||_(L^1 ([0, 1]^2))$ for every integrable kernel $U$. Using random graphs $G(n, 1 slash 2)$, exhibit a sequence of symmetric ${0, 1}$-valued graphons $W_n$ with $||W_n - 1 slash 2||_square -> 0$ while $||W_n - 1 slash 2||_(L^1) = 1 slash 2$.
] <p12-gl-ex-cut-vs-l1>

#exercise([Proof of $t(C_4, G) >= t(K_2, G)^4$])[
  By expressing $t(C_4, W) = op("tr")(T_W^4)$ for the Hilbert--Schmidt integral operator $(T_W f)(x) = integral_0^1 W(x, y) f(y) dif y$ (or applying Cauchy--Schwarz twice to $integral W(x, y) W(y, z) W(z, w) W(w, x)$), prove Sidorenko's inequality for $C_4$: $t(C_4, W) >= t(K_2, W)^4$ for every graphon $W$, with equality iff $W$ is constant a.e.
] <p12-gl-ex-c4-sidorenko>

#exercise("A threshold graphon and irregular partitions")[
  On $[n]$, join distinct $i,j$ exactly when $i+j >= n+1$; the limit graphon is $W(x,y) = bold(1)_(x+y >= 1)$. Compute $t(K_2,W)$ and $t(K_3,W)$. For sufficiently small $epsilon > 0$ and $n$ sufficiently large in terms of $epsilon$, show that any $epsilon$-regular partition satisfying the stronger condition that counts diagonal cells has $Omega(epsilon^(-1))$ parts.
] <p12-gl-ex-half-graph>

#exercise("W-random graphs")[
  Given a graphon $W$, sample $X_1, dots, X_n$ i.i.d. uniformly on $[0, 1]$. Conditional on these samples, connect each unordered pair of distinct vertices $i,j$ independently with probability $W(X_i, X_j)$. Compute the expected homomorphism density $EE[t(F, G(n, W))]$ for any fixed finite simple graph $F$ and show it equals $t(F, W) + O(n^(-1))$.
] <p12-gl-ex-w-random>

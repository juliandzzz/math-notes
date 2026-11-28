#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/12-discrete-mathematics/lib.typ": reading-guide
#import "@preview/cetz:0.5.3"

= Spectral Graph Theory and Expanders <dm-s-chapter>

Connectivity in Chapter 2 asks only whether two vertices can be separated by deleting fewer than $k$ vertices or edges. Yet edge connectivity $lambda(G)$ cannot tell apart a well-knit network from a barbell formed by two large cliques joined by $3$ inter-clique edges: both can have $lambda(G) = 3$, even though splitting half the barbell requires cutting only $3$ edges! Meanwhile, searching all vertex subsets $S$ with $|S| <= n slash 2$ to minimize the expansion ratio $|partial S| slash |S|$ checks exponentially many cuts.

How can linear algebra quantify sparse-cut bottlenecks across all subsets up to half the graph deterministically in a single matrix spectrum---and why does adding a lazy $1 slash 2$ stay-put probability eliminate the periodic oscillation of random walks on bipartite graphs?

#prerequisites[
  - *Formal Part XII Core:* Simple graphs, degrees, connected components, bipartite graphs, odd cycles, and edge connectivity (@dm-g-def-graph, @dm-g-def-connected, @dm-g-thm-odd-cycle, @dm-g-def-connectivity); random-graph thresholds contrasted with deterministic guarantees (@dm-rg-chapter).
  - *Formal Part IV & Part XI Core:* Real matrices, eigenvalues, inner products, Cauchy--Schwarz, and the finite-dimensional real spectral theorem from Part IV, #part-ref(<co3-unit-operators>, [Chapter 5, Linear Operators and Structure]) (#part-ref(<co3-def-matrix>, [matrices]), #part-ref(<co3-def-eigenvalue>, [eigenvalues]), #part-ref(<co3-thm-spectral-real>, [real spectral theorem]), #part-ref(<co3-thm-cauchy-schwarz>, [Cauchy--Schwarz])); discrete-time Markov chain transition matrices from Part XI, #part-ref(<ps-u2-def-markov>, [Chapter 2, Stochastic Processes]) (used only to interpret walk convergence).
  - *Informal intuition (for motivation only):* Vibrational energy of springs on edges and diffusive mixing of a random walker motivate the Laplacian quadratic form and spectral gap.
]

#reading-guide((
  ([Adjacency, Laplacians and eigenvalues], [Fan Chung, *Spectral Graph Theory* (CBMS 92, 1997)], [#("\u{00A7}")1]),
  ([Expansion and expander graphs], [Hoory--Linial--Wigderson, "Expander Graphs and Their Applications," *Bull. AMS* 43 (2006), 439--561], [#("\u{00A7}")#("\u{00A7}")2--3]),
  ([Random walks and spectral gap], [Chung; Hoory--Linial--Wigderson], [#("\u{00A7}")4]),
))

== Matrices and the Laplacian <dm-s-sec-laplacian>

Throughout this chapter, $G = (V, E)$ is a finite simple undirected graph with $n = |V|$. Fixing a vertex ordering indexes $n times n$ matrices; permuting the ordering conjugates $A$, $D$, and $L$ by a permutation matrix, leaving all eigenvalues invariant.

#definition("Adjacency and unnormalized Laplacian matrices")[
  The *adjacency matrix* $A$ and *degree matrix* $D$ of $G$ are the $V times V$ matrices defined by
  $
    A_(u v) &= cases(1 & "if" {u, v} in E, 0 & "otherwise"), \
    D_(u v) &= cases(d(u) & "if" u = v, 0 & "otherwise"),
  $
  and the *unnormalized Laplacian* of $G$ is $L = D - A$. Because $G$ is undirected and loopless, $A$ and $L$ are real symmetric matrices. For $x in RR^V$, write $x_v$ for its coordinate at $v$.
] <dm-s-def-matrices>

For a $3$-vertex path $P_3$ with edges $12$ and $23$, for example, $D = "diag"(1, 2, 1)$ and $L = mat(1, -1, 0; -1, 2, -1; 0, -1, 1)$, whose rows each sum to $0$ (so $L 1 = 0$ for the all-ones vector $1$). Computing $x^T L x$ turns matrix multiplication into an edge-by-edge sum of squared differences.

#theorem("The Laplacian quadratic form and positivity")[
  For every $x in RR^V$,
  $ x^T L x = sum_(u v in E) (x_u - x_v)^2 . $
  In particular, $L$ is positive semidefinite: $x^T L x >= 0$ for every $x in RR^V$, and all eigenvalues of $L$ are nonnegative.
] <dm-s-thm-quadratic>

#proof[
  From $L = D - A$, we expand the two quadratic forms:
  $ x^T D x = sum_(v in V) d(v) x_v^2 quad "and" quad x^T A x = 2 sum_(u v in E) x_u x_v . $
  Each edge $u v$ contributes $x_u^2$ at $u$ and $x_v^2$ at $v$ in the first sum, so $x^T D x = sum_(u v in E) (x_u^2 + x_v^2)$, while each undirected edge appears twice ($u v$ and $v u$) in $x^T A x$. Subtracting yields
  $
    x^T L x
    &= sum_(u v in E) (x_u^2 + x_v^2 - 2 x_u x_v)
    = sum_(u v in E) (x_u - x_v)^2 >= 0 .
  $
  If $L x = lambda x$ for $x != 0$, then $lambda (x^T x) = x^T L x >= 0$, forcing $lambda >= 0$.
]

#recall("The real spectral theorem")[
  By #part-ref(<co3-thm-spectral-real>, [Part IV, Chapter 5, the real spectral theorem]), every real symmetric $n times n$ matrix $L$ has $n$ real eigenvalues (counted with multiplicity) and an orthonormal eigenbasis $u_1, dots, u_n in RR^V$, so algebraic multiplicity equals geometric eigenspace dimension.
]

#theorem("Zero eigenvalues and connected components")[
  The multiplicity of the eigenvalue $0$ of $L$ equals the number $c(G)$ of connected components of $G$. More explicitly, $ker(L)$ consists precisely of the vectors $x in RR^V$ that are constant on each connected component of $G$:
  $
    ker(L) = {x in RR^V : forall C "component of" G, space forall u, v in V(C), space x_u = x_v}.
  $
] <dm-s-thm-components>

*Proof strategy.* Use @dm-s-thm-quadratic to equate $L x = 0$ with $x_u = x_v$ along every edge $u v$, identify component indicator vectors as an orthogonal basis of $ker(L)$, and invoke symmetry of $L$ to match algebraic multiplicity with $dim ker(L)$.

#proof[
  If $L x = 0$, then $x^T L x = sum_(u v in E) (x_u - x_v)^2 = 0$, forcing $x_u = x_v$ on every edge $u v in E$. Inducting along paths shows $x$ is constant on every connected component of $G$. Conversely, if $x$ is constant on each component, then $x_u = x_v$ for every neighbor $u in N(v)$, so $(L x)_v = d(v) x_v - sum_(u in N(v)) x_u = 0$ at every $v in V$, hence $L x = 0$.

  The indicator vectors $1_(C_1), dots, 1_(C_c)$ of the connected components $C_1, dots, C_c$ have disjoint nonempty supports (hence are linearly independent) and span every component-constant vector, so $dim ker(L) = c(G)$. Because $L$ is real symmetric, the real spectral theorem ensures $L$ is diagonalizable, so the algebraic multiplicity of $0$ equals $dim ker(L) = c(G)$.
]

#definition("Algebraic connectivity")[
  For a finite graph $G$ with $n >= 2$, list the eigenvalues of $L$ with multiplicity in nondecreasing order:
  $ 0 = lambda_1 <= lambda_2 <= dots <= lambda_n . $
  The second-smallest eigenvalue $lambda_2$ is the *algebraic connectivity* of $G$ (note $lambda_1 = 0$ always, since $L 1 = 0$).
] <dm-s-def-algebraic-connectivity>

Evaluating the Rayleigh quotient $(x^T L x) slash (x^T x)$ on vectors orthogonal to the all-ones vector $1$ characterizes $lambda_2$ variationally---letting us upper-bound $lambda_2$ by plugging in any zero-sum test vector $x$, such as an adjusted cut indicator!

#proposition("Rayleigh\u{2013}Ritz characterization of algebraic connectivity")[
  For a finite graph $G$ with $n >= 2$,
  $ lambda_2 = min_(x in RR^V, space x != 0, space x dot 1 = 0) frac(x^T L x, x^T x) . $
] <dm-s-prop-rayleigh>

*Proof strategy.* Expand $x perp 1$ in an orthonormal eigenbasis starting with $u_1 = 1 slash sqrt(n)$ so the $u_1$ coordinate vanishes, turning $(x^T L x) slash (x^T x)$ into a weighted average of $lambda_2, dots, lambda_n$.

#proof[
  By #part-ref(<co3-thm-spectral-real>, [Part IV, Chapter 5, real spectral theorem]), pick an orthonormal eigenbasis $u_1, dots, u_n$ of $L$ with $L u_i = lambda_i u_i$ and $u_1 = 1 slash sqrt(n)$ (so $lambda_1 = 0$). Any nonzero $x in RR^V$ satisfying $x dot 1 = 0$ has first coordinate $c_1 = x dot u_1 = 0$, so writing $x = sum_(i = 2)^n c_i u_i$ gives
  $
    frac(x^T L x, x^T x)
    &= frac(sum_(i = 2)^n lambda_i c_i^2, sum_(i = 2)^n c_i^2)
    >= lambda_2 ,
  $
  with equality attained at $x = u_2$ (which satisfies $u_2 dot 1 = 0$ by orthogonality to $u_1$).
]

#corollary("Algebraic connectivity detects connectedness")[
  For a finite graph $G$ with $n >= 2$, $G$ is connected if and only if $lambda_2 > 0$.
] <dm-s-cor-connected>

#proof[
  By @dm-s-thm-components, the multiplicity of $0$ as an eigenvalue of $L$ is $c(G)$. Thus $lambda_2 = 0$ if and only if $c(G) >= 2$, and $lambda_2 > 0$ if and only if $c(G) = 1$.
]

#example("Laplacian spectra of K_2 + K_2, P_4, and K_4")[
  + *Disconnected $K_2 union.sq K_2$:* Its Laplacian is block-diagonal with two copies of $mat(1, -1; -1, 1)$, giving eigenvalues $0, 0, 2, 2$ and $lambda_2 = 0$ ($c(G) = 2$).
  + *Connected path $P_4$:* With $1 - 2 - 3 - 4$, testing $x = (3, 1, -1, -3)^T$ ($x dot 1 = 0$, $x^T x = 20$) gives $x^T L x = 2^2 + 2^2 + 2^2 = 12$, so $lambda_2 <= 12 slash 20 = 0.6$ (the true value is $2 - sqrt(2) approx 0.586 > 0$).
  + *Complete graph $K_4$:* On any $x perp 1$, $A x = -x$ and $D x = 3 x$, so $L x = 4 x$; hence the spectrum is $0, 4, 4, 4$ and $lambda_2 = 4$.
] <dm-s-ex-spectra-small>

#remark("Unnormalized versus normalized Laplacians")[
  The Laplacian here is $D - A$, not the normalized Laplacian, which is $I - D^(-1 slash 2) A D^(-1 slash 2)$ on graphs without isolated vertices. For a $d$-regular graph with $d > 0$, the normalized Laplacian is $L slash d$; keeping $L$ unnormalized preserves the explicit degree factor $d$ in the upper bound $sqrt(2 d lambda_2)$ of @dm-s-thm-cheeger.
] <dm-s-rem-normalization>

== Edge expansion and Cheeger's inequality <dm-s-sec-expansion>

For $n >= 2$, connectedness ($lambda_2 > 0$ or $lambda(G) >= 1$) cannot distinguish a robustly connected network from a graph with a sparse bottleneck. Measuring the minimum ratio of cut edges to the smaller side's size across all subsets up to size $n slash 2$ detects such bottlenecks directly.

#definition("Edge boundary and edge expansion")[
  For $S subset.eq V$, its *edge boundary* is
  $ partial S = {u v in E : |{u, v} inter S| = 1} . $
  When $n >= 2$, the *edge expansion* (or *Cheeger constant*) of $G$ is
  $ h(G) = min_(0 < |S| <= n slash 2) frac(|partial S|, |S|) . $
  Note that the denominator is $|S|$, not $d |S|$.
] <dm-s-def-expansion>

#example("Barbell bottleneck versus complete graph expansion")[
  Let $G$ be two copies of $K_4$ joined by one bridge edge $e$ ($n = 8$, almost $3$-regular with $lambda(G) = 1$). Taking $S$ to be one $K_4$ copy gives $|S| = 4 = n slash 2$ and $|partial S| = 1$, so $h(G) <= 1 slash 4 = 0.25$ (in fact $h(G) = 1 slash 4$). By contrast, in $K_8$, every $S$ of size $s <= 4$ has $|partial S| = s (8 - s)$, minimizing $|partial S| slash s = 8 - s$ at $s = 4$ with $h(K_8) = 4$.
] <dm-s-ex-barbell-expansion>

#example("A single pendant leaf sets h(G) = 1 while balanced cuts are large")[
  In @dm-s-def-expansion, the minimum runs over *all* nonempty subsets $S$ with $1 <= |S| <= n slash 2$, not only balanced bisections with $|S| approx n slash 2$. Attach a single pendant leaf $v$ to one vertex $u_1$ of $K_5$ ($n = 6$, @dm-s-fig-clique-leaf). Taking $S = {v}$ ($|S| = 1 <= 3$) cuts only the single bridge $u_1 v$, so $|partial S| slash |S| = 1$ (and every larger subset $S$ with $1 <= |S| <= 3$ has ratio at least $2$, giving $h(G) = 1$). By contrast, every balanced $3$-versus-$3$ cut places $3$ clique vertices against $2$ clique vertices plus $v$, severing $6$ clique edges if $u_1$ and $v$ lie on the same side (ratio $6 slash 3 = 2$) or $7$ edges---those $6$ clique edges plus the bridge $u_1 v$---if $u_1$ and $v$ lie on opposite sides (ratio $7 slash 3$); thus every balanced bisection cuts at least $6$ edges with minimum ratio $2$. More generally, attaching a leaf to $K_(n - 1)$ fixes $h(G) = 1$ at $S = {v}$ while every cut with $Theta(n)$ vertices on each side has ratio $Theta(n)$. Imposing an extra balance constraint $c n <= |S| <= n slash 2$ produces a genuinely different cut optimization problem.
] <dm-s-ex-clique-leaf>

#figure(
  cetz.canvas(length: 0.9cm, padding: 0.15, {
    import cetz.draw: *
    let ink = rgb("#243B53")
    let muted = rgb("#64748B")
    let warm = rgb("#C2410C")
    let accent = rgb("#1D4ED8")

    for (px, mode) in ((-3.0, 0), (3.0, 1)) {
      let cx = px - 0.55
      let r = 1.15
      // K_5 vertices in a pentagon; u_1 sits on the right at 0 deg
      let pts = range(5).map(k => {
        let a = k * 72deg
        (cx + r * calc.cos(a), r * calc.sin(a))
      })
      let leaf = (cx + r + 1.35, 0.0)
      // Draw K_5 edges
      for i in range(5) {
        for j in range(i + 1, 5) {
          let is-bisect-edge = (mode == 1) and ((i in (0, 4) and j in (1, 2, 3)) or (j in (0, 4) and i in (1, 2, 3)))
          let scol = if is-bisect-edge { accent } else { rgb("#94A3B8") }
          let sw = if is-bisect-edge { 1.35pt } else { 0.8pt }
          line(pts.at(i), pts.at(j), stroke: scol + sw)
        }
      }
      // Bridge to leaf v
      line(pts.at(0), leaf, stroke: (if mode == 0 { warm } else { rgb("#64748B") }) + (if mode == 0 { 1.5pt } else { 1.0pt }))
      // Cut boundary
      if mode == 0 {
        circle(leaf, radius: 0.48, stroke: (paint: warm, thickness: 1.1pt, dash: "dashed"), fill: none)
        content((px + 0.15, -1.65), text(size: 8.5pt, fill: warm)[$S = {v}: |partial S| slash |S| = 1 slash 1 = 1$])
      } else {
        catmull(
          (cx + 0.42, 1.38),
          (cx - 0.44, 1.22),
          (cx - 1.26, 0.84),
          (cx - 1.26, 0.0),
          (cx - 1.20, -0.84),
          (cx - 0.80, -0.96),
          (cx - 0.04, 0.06),
          (cx + 0.62, 0.98),
          close: true,
          stroke: (paint: accent, thickness: 1.1pt, dash: "dashed"),
          fill: none,
        )
        content((px + 0.15, -1.65), text(size: 8.5pt, fill: accent)[$|S| = 3: |partial S| slash |S| = 6 slash 3 = 2$])
      }
      // Draw vertices
      for i in range(5) {
        let p = pts.at(i)
        let in-s-right = (mode == 1 and i in (1, 2, 3))
        let fcol = if in-s-right { rgb("#EFF6FF") } else { white }
        let scol = if in-s-right { accent } else { ink }
        circle(p, radius: 0.14, fill: fcol, stroke: scol + 1pt)
      }
      circle(leaf, radius: 0.14, fill: if mode == 0 { rgb("#FFF7ED") } else { white }, stroke: (if mode == 0 { warm } else { ink }) + 1pt)
      content((leaf.at(0) + 0.02, 0.3), text(size: 8.5pt, fill: ink)[$v$])
      content((pts.at(0).at(0) + 0.14, 0.30), text(size: 8pt, fill: ink)[$u_1$])
    }
  }),
  caption: [In $K_5$ with a pendant leaf $v$ ($n = 6$), $h(G) = 1$ is attained by the singleton $S = {v}$ (left), whereas the shown balanced $3$-versus-$3$ cut (right) severs $6$ clique edges and has ratio $2$ (every balanced $3$-versus-$3$ cut severs at least $6$ edges).],
  kind: "diagram",
  supplement: [Diagram],
  placement: none,
) <dm-s-fig-clique-leaf>

Cheeger's inequalities prove that for $d$-regular graphs, the easily computed spectral parameter $lambda_2$ sandwiches the combinatorially defined expansion $h(G)$ within a quadratic factor.

#theorem("Cheeger bounds for finite regular graphs")[
  Let $G$ be a finite simple $d$-regular graph with $d >= 1$ and $n >= 2$. With $lambda_2$ the second-smallest eigenvalue of $L$ and $h(G)$ as in @dm-s-def-expansion,
  $ frac(lambda_2, 2) <= h(G) <= sqrt(2 d lambda_2) . $
] <dm-s-thm-cheeger>

#reference-note[
  These are the standard Cheeger inequalities in the unnormalized $d$-regular convention; dividing by $d$ yields $Phi(G)^2 slash 2 <= lambda_2 slash d <= 2 Phi(G)$ for normalized expansion $Phi(G) = h(G) slash d$. The easy lower bound $lambda_2 slash 2 <= h(G)$ is proved by inserting $x = 1_S - (|S| slash n) 1$ into @dm-s-prop-rayleigh (@dm-s-exer-cut-vector). The hard upper bound $h(G) <= sqrt(2 d lambda_2)$ uses a sweep-cut level-set argument along an eigenvector for $lambda_2$ and is cited here without proof; see Fan Chung, *Spectral Graph Theory* (CBMS 92, 1997), and Hoory--Linial--Wigderson, *Bull. AMS* 43 (2006), 439--561.
]

#example("The triangle's Laplacian and expansion")[
  Let $G = C_3$ have vertices $1, 2, 3$ and edges $12, 23, 31$ ($d = 2$). Its matrices are
  $
    A = mat(0, 1, 1; 1, 0, 1; 1, 1, 0), quad
    L = mat(2, -1, -1; -1, 2, -1; -1, -1, 2) .
  $
  The constant vector $(1, 1, 1)^T$ has eigenvalue $0$, and every vector $x$ with $x_1 + x_2 + x_3 = 0$ satisfies $L x = 3 x$, giving spectrum $0, 3, 3$ and $lambda_2 = 3$. For $x = (1, 0, -1)^T$, the quadratic form checks $(1 - 0)^2 + (0 + 1)^2 + (-1 - 1)^2 = 6 = 3 dot 2$. Since $n = 3$, every subset with $0 < |S| <= 3 slash 2$ is a singleton with $2$ boundary edges, so $h(C_3) = 2$. @dm-s-thm-cheeger gives $3 slash 2 <= 2 <= sqrt(12) approx 3.46$, so both bounds hold strictly.
] <dm-s-ex-c3>

== Expander families and spectral gap <dm-s-sec-expanders>

Because a connected graph with at least two vertices has positive expansion, asymptotic expansion asks whether $h(G_i)$ stays bounded away from zero along an infinite sequence of bounded-degree graphs.

#definition("A fixed-degree expander family")[
  A sequence $(G_i)_(i >= 1)$ of finite simple graphs is a *$d$-regular expander family* (for a fixed integer $d >= 1$) if each $G_i$ is $d$-regular, $|V(G_i)| -> infinity$, and there exists a uniform constant $epsilon > 0$ bounding $h(G_i)$ away from zero across the whole sequence:
  $
    &(forall i >= 1, space G_i "is" d"-regular") \
    &and lim_(i -> infinity) |V(G_i)| = infinity \
    &and exists epsilon > 0, space forall i >= 1, space h(G_i) >= epsilon.
  $
] <dm-s-def-expander-family>

#corollary("Expansion and spectral gap are equivalent at fixed degree")[
  In a $d$-regular expander family with fixed $d$ and $h(G_i) >= epsilon > 0$, the algebraic connectivity satisfies $lambda_2(G_i) >= epsilon^2 slash (2 d)$ uniformly. Conversely, if $lambda_2(G_i) >= gamma > 0$ uniformly, then $h(G_i) >= gamma slash 2$ uniformly.
] <dm-s-cor-expansion-gap>

#proof[
  By @dm-s-thm-cheeger, $epsilon <= h(G_i) <= sqrt(2 d lambda_2(G_i))$, squaring and dividing by $2 d$ yields $lambda_2(G_i) >= epsilon^2 slash (2 d)$. Conversely, $h(G_i) >= lambda_2(G_i) slash 2 >= gamma slash 2$. Thus for constant $d$, uniform edge expansion and a uniform Laplacian spectral gap imply one another.
]

Fixing $d$ is essential: if $d = d(n)$ grows with $n$ (as in dense random graphs of @dm-rg-chapter), $epsilon^2 slash (2 d)$ shrinks to $0$ unless both $h(G)$ and $lambda_2$ are normalized by $d$.

== Random walks <dm-s-sec-random-walks>

#recall("Bipartite graphs and odd cycles")[
  By @dm-g-def-bipartite and @dm-g-thm-odd-cycle, a finite graph is bipartite if and only if it has no odd cycles; every step along an edge flips parts between $A$ and $B$.
]

On a $d$-regular graph, a random walker picks a uniform neighbor at each step. Passing from a simple random walk to a *lazy* walk prevents bipartite parity oscillations while expressing convergence directly through $lambda_2$.

#definition("Transition matrices for regular-graph walks")[
  For a finite $d$-regular graph with $d >= 1$, its *simple random-walk transition matrix* is $P = A slash d$. The *lazy random walk* stays at its current vertex with probability $1 slash 2$ and otherwise takes one step of $P$; its transition matrix is
  $ Q = frac(1, 2) (I + P) . $
] <dm-s-def-random-walk>

#proposition("The Laplacian gap controls lazy-walk contraction")[
  If $G$ is connected and $d$-regular ($n >= 2$), then $P = I - L slash d$ and $Q = I - L slash (2 d)$. The uniform distribution $u = (1 slash n, dots, 1 slash n)^T$ is stationary ($Q u = u$), and on the subspace $1^perp = {x in RR^V : x dot 1 = 0}$ of mean-zero functions, the Euclidean operator norm of $Q$ is
  $ ||Q|_(1^perp)||_2 = 1 - frac(lambda_2, 2 d) < 1 . $
] <dm-s-prop-lazy-gap>

*Proof strategy.* Substitute $A = d I - L$, bound all eigenvalues of $L$ inside $[0, 2 d]$ via $(x_u - x_v)^2 <= 2 x_u^2 + 2 x_v^2$ in @dm-s-thm-quadratic, so every eigenvalue of $Q$ lies in $[0, 1]$, and read the maximum eigenvalue on $1^perp$ using connectedness ($lambda_2 > 0$).

#proof[
  Since $L = d I - A$, substituting $A = d I - L$ gives $P = (d I - L) slash d = I - L slash d$ and $Q = (2 I - L slash d) slash 2 = I - L slash (2 d)$. Because $L 1 = 0$, $Q 1 = 1$, and symmetry of $Q$ gives $u^T Q = u^T$, so $u = (1 slash n) 1$ is stationary. For any $x in RR^V$, @dm-s-thm-quadratic and $(x_u - x_v)^2 <= 2 x_u^2 + 2 x_v^2$ yield
  $
    0 <= x^T L x <= 2 sum_(u v in E) (x_u^2 + x_v^2) = 2 d sum_(v in V) x_v^2 = 2 d (x^T x) ,
  $
  so every eigenvalue $lambda_i$ of $L$ lies in $[0, 2 d]$. Hence the eigenvalues of $Q = I - L slash (2 d)$ are $1 - lambda_i slash (2 d) in [0, 1]$ (nonnegative!). Restricting to the $Q$-invariant subspace $1^perp$, the orthonormal eigenbasis $u_2, dots, u_n$ has eigenvalues $0 <= 1 - lambda_n slash (2 d) <= dots <= 1 - lambda_2 slash (2 d)$. Since $Q$ is real symmetric, its Euclidean operator norm on $1^perp$ equals its largest eigenvalue magnitude there, namely $1 - lambda_2 slash (2 d)$---which is strictly less than $1$ by @dm-s-cor-connected.
]

#example("Periodic simple walk versus instant mixing lazy walk on K_2")[
  On $G = K_2$ ($d = 1$, bipartite!), $A = mat(0, 1; 1, 0)$ and $L = mat(1, -1; -1, 1)$ with $lambda_2 = 2$. For the non-lazy walk $P = A$, the initial distribution $(1, 0)^T$ alternates $(1, 0)^T -> (0, 1)^T -> (1, 0)^T$ forever (reflecting eigenvalue $-1$ of $P$ on $(1, -1)^T$), never converging! By contrast, $Q = (I + P) slash 2 = mat(1 slash 2, 1 slash 2; 1 slash 2, 1 slash 2)$ shifts eigenvalue $-1$ to $0 = 1 - lambda_2 slash (2 d)$, sending $(1, 0)^T$ to the stationary distribution $(1 slash 2, 1 slash 2)^T$ in a single step.
] <dm-s-ex-lazy-vs-nonlazy>

More generally, on any connected bipartite $d$-regular graph with $d >= 1$, setting $+1$ on one part and $-1$ on the other gives $P x = -x$ and $L x = 2 d x$ ($lambda_n = 2 d$). Laziness shifts $-1$ to $0$, making $lambda_2 > 0$ alone sufficient for $L^2$ convergence to the uniform distribution from every initial distribution. For the non-lazy walk, convergence to uniform from every initial distribution requires both connectedness and non-bipartiteness.

Returning to the opening contrast, the Laplacian spectrum turns exponential cut searching into linear algebra: $lambda_2 > 0$ detects connectedness, Cheeger's inequalities tie $lambda_2$ to the edge expansion $h(G)$ minimized over all cuts whose smaller side has size at most $n slash 2$ (whereas adding a constant-fraction balance requirement on both sides poses a different cut problem), and $lambda_2 slash (2 d)$ sets the $L^2$ contraction rate of the lazy random walk.

#key-idea[
  For $d$-regular graphs, edge expansion $h(G)$ and Laplacian algebraic connectivity $lambda_2$ are two sides of robust connectivity (Cheeger's inequalities). Through $Q = I - L slash (2 d)$, laziness removes bipartite periodicity ($lambda_n = 2 d$), making $1 - lambda_2 slash (2 d)$ the exact one-step $L^2$ contraction factor on mean-zero distributions.
]

#reference-note[
  Fan R. K. Chung, *Spectral Graph Theory* (CBMS 92, AMS, 1997), and Shlomo Hoory, Nathan Linial, and Avi Wigderson, "Expander Graphs and Their Applications," *Bull. AMS* 43 (2006), 439--561, treat Laplacians, Cheeger inequalities, expander families, and random walks. The quadratic form, kernel/component theorem, Rayleigh--Ritz formula, connectedness equivalence, expander equivalence, and lazy-walk contraction are proved here; the upper Cheeger inequality $h(G) <= sqrt(2 d lambda_2)$ is cited.
]

== Exercises <dm-s-sec-exercises>

#exercise("The four-cycle")[
  For $C_4$, write down $A$ and $L$, determine all Laplacian eigenvalues, and compute $h(C_4)$ directly from the subsets of size at most $2$. Check both sides of @dm-s-thm-cheeger.
] <dm-s-exer-c4>

#exercise("A cut vector and one Cheeger inequality")[
  Let $G$ be a finite $d$-regular graph on $n >= 2$ vertices and let $emptyset != S subset.eq V$ have $s = |S| <= n slash 2$. Set $x = 1_S - (s slash n) 1$, where $1_S$ and $1$ are the indicator vectors of $S$ and $V$. Show that $x$ is perpendicular to the constant vector, $x^T L x = |partial S|$, and $x^T x = s (1 - s slash n)$. Use the variational characterization of $lambda_2$ to deduce
  $
    lambda_2
    &<= frac(n |partial S|, s (n - s))
    <= frac(2 |partial S|, s) .
  $
  Taking $S$ that minimizes $h(G)$ proves $lambda_2 slash 2 <= h(G)$. This is only the easier direction of Cheeger's inequalities; it does not prove the other bound.
] <dm-s-exer-cut-vector>

#exercise("Spectral certificate for a family")[
  Suppose $(G_i)$ is a fixed-$d$ family with $lambda_2(G_i) >= 0.08$ for every $i$, where $d = 4$. Use @dm-s-thm-cheeger to give a uniform lower bound on $h(G_i)$. Conversely, what uniform lower bound on $lambda_2(G_i)$ follows if $h(G_i) >= 0.3$ for every $i$? State which Cheeger inequality you use each time.
] <dm-s-exer-family>

#exercise("Walk on a bipartite graph")[
  On $K_(2, 2)$, find the eigenvalues of $P$ and $Q$. Identify the eigenvector responsible for periodicity of the non-lazy walk and verify the lazy-walk contraction factor from @dm-s-prop-lazy-gap.
] <dm-s-exer-walk>

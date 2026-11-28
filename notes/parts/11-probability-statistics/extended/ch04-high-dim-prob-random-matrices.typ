#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note, pdf-math-break, pdf-math-align
#import "/notes/common/tables.typ": data-table

= High-Dimensional Probability, Measure Concentration, and Random Matrices <p11-note-high-dim-prob>

Classical limit theorems in Core Chapter 1 (@ps-u1-unit) describe fixed-dimensional averages as sample size $n -> infinity$. Modern probability, statistics, randomized algorithms, and mathematical physics operate in the *high-dimensional non-asymptotic regime* where dimension $d$ grows alongside (or exceeds) $n$. Three phenomena dominate this regime: sharp non-asymptotic tail bounds for *sub-Gaussian* and *sub-exponential* sums, *concentration of measure* for Lipschitz functions on high-dimensional product and Gaussian spaces, and universal macroscopic eigenvalue laws (*Wigner semicircle* and *Marchenko--Pastur*) for large random matrices---forming the probabilistic engine behind randomized numerical linear algebra (#note-ref(<p13-note-rnla-inverse>, [Part XIII Extended Note 3])).

== Sub-Gaussian and Sub-Exponential Concentration <p11-hdp-sec-subgaussian>

#definition("Sub-Gaussian and sub-exponential random variables")[
  Let $X$ be a real-valued random variable with mean $EE[X] = 0$.
  + $X$ is *$sigma^2$-sub-Gaussian* ($X in op("SG")(sigma^2)$) if its moment generating function satisfies
    $
      EE[e^(lambda X)] <= exp((lambda^2 sigma^2) / 2) quad forall lambda in RR.
    $
  + $X$ is *$(nu, b)$-sub-exponential* ($X in op("SE")(nu^2, b)$) if
    $
      EE[e^(lambda X)] <= exp((lambda^2 nu^2) / 2) quad forall |lambda| < 1 / b.
    $
] <p11-hdp-def-subgaussian>

#theorem("Hoeffding, Bernstein, and Chernoff tail bounds")[
  Let $X_1, dots, X_n$ be independent centered random variables.
  + *(Hoeffding's lemma and inequality)* If $X_i in [a_i, b_i]$ almost surely, then $X_i in op("SG")((b_i - a_i)^2 slash 4)$, and for every $t > 0$,
    $
      PP(|sum_(i = 1)^n X_i| >= t) <= 2 exp(- (2 t^2) / (sum_(i = 1)^n (b_i - a_i)^2)).
    $
    If every interval has length zero, the probability is zero.
  + *(Sub-Gaussian additivity)* If $X_i in op("SG")(sigma_i^2)$ independently, then $sum_(i = 1)^n X_i in op("SG")(sum_i sigma_i^2)$ and $PP(|sum_i X_i| >= t) <= 2 exp(-t^2 slash (2 sum_i sigma_i^2))$. If $sum_i sigma_i^2 = 0$, the sum is constant zero almost surely.
  + *(Sub-exponential Bernstein tail)* If $X_i in op("SE")(nu_i^2, b)$ independently with $nu_*^2 = sum_i nu_i^2$, then for all $t > 0$,
    $
      PP(|sum_(i = 1)^n X_i| >= t) <= 2 exp(- 1 / 2 min(t^2 / nu_*^2, t / b)).
    $
    If $nu_*^2 = 0$, interpret the first term in the minimum as $infinity$.
] <p11-hdp-thm-hoeffding-bernstein>

#proof[
  For part (2), independence gives $EE[exp(lambda sum_i X_i)] = product_i EE[e^(lambda X_i)] <= exp(lambda^2 (sum_i sigma_i^2) slash 2)$. Applying Markov's inequality to $e^(lambda S_n)$ ($lambda > 0$) gives $PP(S_n >= t) <= exp(lambda^2 sigma^2 slash 2 - lambda t)$; optimizing at $lambda = t slash sigma^2$ gives $exp(-t^2 slash (2 sigma^2))$, and repeating for $-S_n$ yields the two-sided factor $2$.
  For Hoeffding's lemma in (1), set $psi(lambda) := log EE[e^(lambda X)]$. Its second derivative $psi''(lambda) = op("Var")_(Q_lambda)(X)$ is the variance of $X$ under the exponentially tilted law $dif Q_lambda prop e^(lambda x) dif P_X$ supported on $[a, b]$. Any variable supported on $[a, b]$ has variance at most $(b - a)^2 slash 4$ (bound its variance by the second moment around the midpoint, using $(X - (a + b) slash 2)^2 <= (b - a)^2 slash 4$; equality holds for equal mass at the endpoints). Since $psi(0) = 0$ and $psi'(0) = EE[X] = 0$, Taylor's theorem yields $psi(lambda) <= lambda^2 (b - a)^2 slash 8$.
   For (3), minimize $lambda^2 nu_*^2 slash 2 - lambda t$ over $0 <= lambda < 1 slash b$. If $t < nu_*^2 slash b$, use $lambda = t slash nu_*^2$ to obtain $-t^2 slash (2 nu_*^2)$. Otherwise take $lambda arrow.t 1 slash b$ in the bound to obtain $nu_*^2 slash (2 b^2) - t slash b <= -t slash (2 b)$. Apply the same argument to $-sum_i X_i$ and add the two tail probabilities.
] <p11-hdp-proof-hoeffding-bernstein>

== Concentration of Measure and the Johnson--Lindenstrauss Lemma <p11-hdp-sec-concentration>

Independence gives concentration not merely for linear sums, but for *arbitrary* nonlinear functions whose sensitivity to each coordinate (or Euclidean gradient) is bounded.

#theorem("Bounded differences (McDiarmid) and Gaussian concentration")[
  + *(McDiarmid's inequality)* Let $X_1, dots, X_n$ be independent random variables and let the measurable function $f : cal(X)_1 times dots.c times cal(X)_n -> RR$ satisfy the bounded-difference property $|f(x_1, dots, x_i, dots, x_n) - f(x_1, dots, x_i', dots, x_n)| <= c_i$ for every $i$ and all values. Then for all $t > 0$,
    $
      PP(|f(X_1, dots, X_n) - EE[f(X)]| >= t) <= 2 exp(- (2 t^2) / (sum_(i = 1)^n c_i^2)).
    $
    If all $c_i$ vanish, the probability is zero.
  + *(Gaussian Lipschitz concentration)* If $g ~ cal(N)(0, I_d)$ and $f : RR^d -> RR$ is $L$-Lipschitz ($|f(x) - f(y)| <= L ||x - y||_2$), then $f(g) - EE[f(g)] in op("SG")(L^2)$ and
    $
      PP(|f(g) - EE[f(g)]| >= t) <= 2 exp(- t^2 / (2 L^2)) quad forall t > 0.
    $
    If $L = 0$, the probability is zero.
] <p11-hdp-thm-concentration>

#proof[
  For McDiarmid's inequality, form the Doob martingale $M_k := EE[f(X) | X_1, dots, X_k]$ ($M_0 = EE[f(X)]$, $M_n = f(X)$) with increments $D_k = M_k - M_(k - 1)$. Conditioning on $(X_1, dots, X_(k - 1))$, $D_k$ is centered and ranges over an interval of length at most $c_k$, so Hoeffding's lemma gives $EE[e^(lambda D_k) | cal(F)_(k - 1)] <= exp(lambda^2 c_k^2 slash 8)$. Iterating the tower property inductively yields $EE[e^(lambda (M_n - M_0))] <= exp(lambda^2 sum_k c_k^2 slash 8)$, and the Chernoff step concludes.
  For Gaussian concentration (Maurey--Pisier interpolation): assume $f in C^1$ with $||nabla f||_2 <= L$, let $g'$ be an independent copy of $g$, and set $g_theta := g sin theta + g' cos theta$ for $theta in [0, pi slash 2]$. Then $(g_theta, g_theta')$ has the same distribution as $(g, g')$, and by Jensen's inequality
  $
    EE[e^(lambda (f(g) - EE[f(g)]))] #pdf-math-align <= EE_(g, g')[e^(lambda (f(g) - f(g')))] #pdf-math-break
    #pdf-math-align = EE[exp(lambda integral_0^(pi slash 2) lr(chevron.l nabla f(g_theta), g_theta' chevron.r) dif theta)] #pdf-math-break
    #pdf-math-align <= 2 / pi integral_0^(pi slash 2) EE[exp((pi lambda) / 2 lr(chevron.l nabla f(g_theta), g_theta' chevron.r))] dif theta.
  $
   Conditioning on $g_theta$ yields the weaker MGF bound $exp(pi^2 lambda^2 L^2 slash 8)$. For the stated sharp bound, the Gaussian log-Sobolev inequality applied to $e^(lambda f)$ gives $lambda a'(lambda) - a(lambda) <= lambda^2 L^2 slash 2$, where $a(lambda) = log EE[e^(lambda f(g))]$. For $lambda > 0$, integrate $(a(lambda) slash lambda)' <= L^2 slash 2$ from $0$ using $lim_(lambda arrow.b 0) a(lambda) slash lambda = EE[f(g)]$; use $-f$ for negative $lambda$. This proves the claimed proxy for smooth $f$. Smooth convolution approximates a Lipschitz $f$ uniformly without increasing its Lipschitz constant, so the same MGF bound passes to the limit. Apply the Chernoff bound from @p11-hdp-thm-hoeffding-bernstein.
] <p11-hdp-proof-concentration>

#theorem("Johnson\u{2013}Lindenstrauss dimensionality reduction lemma")[
   Let $x_1, dots, x_N in RR^d$, $N >= 2$, and $epsilon in (0, 1 slash 2)$. Choose an integer $m >= 11 epsilon^(-2) log N$ and let $G in RR^(m times d)$ have i.i.d. $cal(N)(0, 1)$ entries, setting $Phi := m^(-1 slash 2) G$. Then with positive probability (and probability at least $1 - N^(-1)$ for $m >= 16 epsilon^(-2) log N$),
  $
    (1 - epsilon) ||x_i - x_j||_2^2 <= ||Phi x_i - Phi x_j||_2^2 <= (1 + epsilon) ||x_i - x_j||_2^2 quad forall 1 <= i < j <= N.
  $
] <p11-hdp-thm-jl>

#proof[
   For a unit vector $u$, $||G u||_2^2$ has the $chi_m^2$ law. Using the MGF $(1 - 2 lambda)^(-m slash 2)$ and optimizing the Chernoff bound gives upper-tail exponent $m (epsilon - log(1 + epsilon)) slash 2$ and lower-tail exponent $m (-epsilon - log(1 - epsilon)) slash 2$, which is at least as large. The upper-tail exponent is at least $3 m epsilon^2 slash 16$: after division by $m epsilon^2$ it equals $1 slash 2 integral_0^1 s slash (1 + epsilon s) dif s$. Jensen's inequality for the probability density $2s$ on $[0,1]$ bounds this below by $1 slash (4 (1 + 2 epsilon slash 3)) >= 3 slash 16$. Hence
  $
     PP(| ||Phi u||_2^2 - 1 | >= epsilon) <= 2 exp(-3 m epsilon^2 slash 16).
  $
   Ignore coincident pairs, for which the desired inequalities hold automatically. A union bound over the remaining unit directions $u_(i j) = (x_i - x_j) slash ||x_i - x_j||_2$ gives failure probability at most $N (N - 1) exp(-3 m epsilon^2 slash 16)$. This is less than $1$ for $m >= 11 epsilon^(-2) log N$ and at most $N^(-1)$ for $m >= 16 epsilon^(-2) log N$.
] <p11-hdp-proof-jl>

== Random Matrices and Wigner's Semicircle Law <p11-hdp-sec-rmt>

In high dimension $n -> infinity$, the empirical spectrum of a large symmetric random matrix ceases to fluctuate randomly and concentrates around a deterministic universal distribution.

#definition("Wigner matrix and empirical spectral distribution")[
  A *Wigner matrix* of size $n$ is a real symmetric random matrix $W_n = (1 slash sqrt(n)) X_n in RR^(n times n)$ whose upper-triangular entries $(X_(i j))_(1 <= i <= j <= n)$ are independent centered random variables with $op("Var")(X_(i j)) = 1$ for $i < j$ and uniformly bounded moments. Ordering its real eigenvalues $lambda_1 <= dots.c <= lambda_n$, its *empirical spectral distribution* (ESD) is the random probability measure
  $
    mu_(W_n) := 1 / n sum_(i = 1)^n delta_(lambda_i).
  $
  Its $k$-th moment equals the normalized trace $integral x^k dif mu_(W_n)(x) = (1 slash n) op("tr")(W_n^k)$.
] <p11-hdp-def-wigner>

#theorem("Wigner's semicircle law")[
  Let $W_n$ be a sequence of Wigner matrices with uniformly bounded moments. Then as $n -> infinity$, the empirical spectral distribution $mu_(W_n)$ converges weakly in probability to the *Wigner semicircle distribution* $mu_"sc"$ supported on $[-2, 2]$:
  $
    dif mu_"sc" (x) := 1 / (2 pi) sqrt(4 - x^2) dot bold(1)_([-2, 2])(x) dif x,
  $
  whose even moments are the Catalan numbers $C_m = (1 slash (m + 1)) binom(2 m, m)$ and whose odd moments vanish:
  $
    lim_(n -> infinity) 1 / n EE[op("tr")(W_n^k)] = cases(C_m & "if" k = 2 m, 0 & "if" k "is odd").
  $
] <p11-hdp-thm-wigner>

#proof[
  We prove the moment convergence (which determines the compactly supported law $mu_"sc"$ uniquely by Weierstrass approximation, while variance decay $op("Var")(n^(-1) op("tr")(W_n^k)) = O(n^(-2))$ yields convergence in probability). Expanding the normalized trace gives
  $
    1 / n EE[op("tr")(W_n^k)] = 1 / (n^(k slash 2 + 1)) sum_(i_1, dots, i_k = 1)^n EE[X_(i_1 i_2) X_(i_2 i_3) dots.c X_(i_k i_1)].
  $
  Each closed walk $gamma = (i_1, i_2, dots, i_k, i_1)$ defines an undirected graph $G_gamma$ with $v$ vertices and $e$ distinct edges. Because entries are independent with mean $0$, any walk traversing some edge only once contributes expectation $0$. Thus every surviving walk traverses each edge at least twice, so $2 e <= k$. Since $G_gamma$ is connected, $v <= e + 1 <= k slash 2 + 1$, with equality iff $k = 2 m$ is even, $e = m$, $v = m + 1$ (so $G_gamma$ is a *tree* on $m + 1$ vertices), and every edge of the tree is traversed *exactly twice* (once in each direction).
  Each non-tree class has $v <= k slash 2$ vertices, contributing at most $O(n^(k slash 2) slash n^(k slash 2 + 1)) = O(n^(-1)) -> 0$. For $k = 2 m$, a tree walk of length $2 m$ traversing each edge twice encodes a valid Dyck path of length $2 m$ (up-steps visiting a new vertex, down-steps backtracking along the tree), and there are $C_m$ such Dyck shapes; each admits $n (n - 1) dots.c (n - m) = n^(m + 1) (1 + O(n^(-1)))$ vertex labelings and expectation $product_(e) op("Var")(X_e) = 1$. Hence $n^(-1) EE[op("tr")(W_n^(2 m))] -> C_m$, matching $integral_(-2)^2 x^(2 m) dif mu_"sc"(x) = C_m$ (verified by $x = 2 cos theta$).

   For the variance, two trace walks can contribute nonzero covariance only if they share an edge and every edge of the union occurs at least twice in the two walks together. Their union is connected and has at most $k$ distinct edges. The upper vertex count $k + 1$ would require a tree with every edge traversed twice in total; a shared tree edge must be crossed at least twice by each closed walk, ruling out this count. Thus there are at most $k$ vertices and the normalization $n^(-k-2)$ gives variance $O(n^(-2))$. Chebyshev and Borel--Cantelli then give convergence of all trace moments on a common event of probability one. Bounded second moments give tightness, and bounded higher even moments allow passage of each moment to any weak subsequential limit. The limiting moments determine the semicircle law uniquely, so the empirical measures converge weakly there (in particular in probability).
] <p11-hdp-proof-wigner>

#remark("Sample covariance matrices and the Marchenko\u{2013}Pastur law")[
  When $X in RR^(p times n)$ has i.i.d. centered entries of variance $1$ and $p slash n -> gamma in (0, infinity)$ (*high-dimensional sample covariance* $S_n = (1 slash n) X X^top$), the same moment/Stieltjes-transform method yields the *Marchenko--Pastur law* supported on $[(1 - sqrt(gamma))^2, (1 + sqrt(gamma))^2]$ with density $(2 pi gamma x)^(-1) sqrt((lambda_+ - x)(x - lambda_-))$ (plus a point mass $1 - 1 slash gamma$ at $0$ when $gamma > 1$). This explains why the sample covariance matrix fails to approximate $I_p$ in operator norm unless $n >> p$.
] <p11-hdp-rem-mp>

== Exercises <p11-hdp-sec-exercises>

#exercise("Sub-Gaussian equivalence of moments and tails")[
  Show that if $X$ satisfies $PP(|X| >= t) <= 2 exp(-t^2 slash (2 K^2))$ for all $t > 0$, then for every integer $p >= 1$, $EE[|X|^p] <= 2 (2 K^2)^(p slash 2) Gamma(p slash 2 + 1)$, and hence $(EE[|X|^p])^(1 slash p) = O(K sqrt(p))$.
] <p11-hdp-ex-moments>

#exercise("Concentration of the Euclidean norm of a Gaussian vector")[
  Apply @p11-hdp-thm-concentration to the $1$-Lipschitz function $f(x) = ||x||_2$ for $g ~ cal(N)(0, I_d)$ to prove that $PP(| ||g||_2 - sqrt(d) | >= t) <= 2 exp(-c t^2)$ for a universal constant $c > 0$, showing that $cal(N)(0, I_d)$ concentrates in a thin shell of width $O(1)$ around the sphere of radius $sqrt(d)$.
] <p11-hdp-ex-gaussian-shell>

#exercise([Operator norm of a Gaussian matrix via an $epsilon$-net])[
  Recall that the unit sphere $SS^(n - 1)$ admits a $1 slash 4$-net $cal(N)$ of cardinality $|cal(N)| <= 9^n$, and $||A||_"op" <= 2 max_(u in cal(N)) |lr(chevron.l u, A u chevron.r)|$ for symmetric $A$. Use this and a union bound to show that for a symmetric Gaussian Wigner matrix $W_n$, $PP(||W_n||_"op" >= C) <= 2 e^(-c n)$ for universal constants $C, c > 0$.
] <p11-hdp-ex-net-opnorm>

#exercise("Catalan moments of the semicircle density")[
  Substitute $x = 2 cos theta$ into $integral_(-2)^2 x^(2 m) (2 pi)^(-1) sqrt(4 - x^2) dif x$ and integrate by parts (or expand $(e^(i theta) + e^(-i theta))^(2 m)$) to verify explicitly that the $2 m$-th moment equals the Catalan number $C_m = (m + 1)^(-1) binom(2 m, m)$.
] <p11-hdp-ex-catalan-moments>

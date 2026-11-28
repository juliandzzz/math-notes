#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Computational Learning Theory <p16-note-learning-theory>

Part XI developed classical mathematical statistics---parameter estimation, minimax lower bounds, and convergence of empirical CDFs. Computational learning theory (initiated by Leslie Valiant) adds two orthogonal dimensions: *distribution-free* generalization over arbitrary unknown input distributions $cal(D)$, and *polynomial-time* computability of the learner.

== Valiant's PAC Model and Finite Hypothesis Classes <p16-lt-sec-pac>

#definition("PAC learnability")[
  Let $cal(X)$ be a measurable input space and $cal(H) subset.eq {0, 1}^cal(X)$ a *hypothesis class* of measurable functions. For any distribution $cal(D)$ on $cal(X)$ and target concept $c in cal(H)$, the *true error* of $h : cal(X) -> {0, 1}$ is $L_(cal(D), c)(h) := "Pr"_(x tilde cal(D))[h(x) != c(x)]$, and its *empirical error* on an i.i.d. sample $S = ((x_1, c(x_1)), dots, (x_m, c(x_m)))$ is $hat(L)_S(h) := frac(1, m) sum_(i=1)^m bold(1)_[h(x_i) != c(x_i)]$.
  $cal(H)$ is *Probably Approximately Correctly (PAC) learnable* with sample complexity $m(epsilon, delta)$ if there is a learning algorithm $A$ that, for every $epsilon, delta in (0, 1)$, every distribution $cal(D)$, and every $c in cal(H)$, given $epsilon, delta$ and $m >= m(epsilon, delta)$ i.i.d. labeled examples outputs $h$ satisfying $"Pr"[L_(cal(D), c)(h) <= epsilon] >= 1 - delta$. It is *efficiently PAC learnable* if $A$ runs in time $"poly"(1 / epsilon, 1 / delta, n)$ on polynomial-size samples, where $n$ bounds the representation sizes of inputs and, where applicable, of the target.
] <p16-lt-def-pac>

#proposition("Occam's Razor for finite hypothesis classes")[
  If $cal(H)$ is finite, then any Empirical Risk Minimizer (ERM) outputting $h in cal(H)$ with $hat(L)_S(h) = 0$ (consistent with $S$) PAC-learns $cal(H)$ with sample complexity
  $
    m(epsilon, delta) <= ceil(frac(1, epsilon) ln(frac(|cal(H)|, delta))).
  $
] <p16-lt-prop-occam>

#proof[
  Call $h in cal(H)$ *bad* if $L_(cal(D), c)(h) > epsilon$. For any fixed bad $h$, the probability that $h$ agrees with $c$ on all $m$ independent draws is $(1 - L_(cal(D), c)(h))^m < (1 - epsilon)^m <= e^(- epsilon m)$. By the union bound over at most $|cal(H)|$ bad hypotheses, the probability that *any* bad hypothesis is consistent with $S$ is at most $|cal(H)| e^(- epsilon m) <= delta$ whenever $m >= (1 / epsilon) ln(|cal(H)| / delta)$.
]

== VC Dimension, Sauer--Shelah, and Rademacher Complexity <p16-lt-sec-vc>

Infinite classes such as halfspaces in $RR^d$ cannot be bounded by $|cal(H)|$. Vapnik and Chervonenkis showed that distribution-free learnability is governed *exactly* by a single combinatorial parameter.

#definition("Shattering, growth function, and VC dimension")[
  For $cal(H) subset.eq {0, 1}^cal(X)$ and a finite subset $C = {x_1, dots, x_m} subset.eq cal(X)$, the *restriction* is $cal(H)|_C := { (h(x_1), dots, h(x_m)) | h in cal(H) } subset.eq {0, 1}^m$. We say $cal(H)$ *shatters* $C$ if $|cal(H)|_C| = 2^m$.
  + The *growth function* is $tau_cal(H)(m) := max_(|C| <= m) |cal(H)|_C|$.
  + The *VC dimension* $"VC"(cal(H))$ is the largest integer $d$ such that $tau_cal(H)(d) = 2^d$ (or $infinity$ if unbounded).
] <p16-lt-def-vc>

Remarkably, once $m$ exceeds $d = "VC"(cal(H))$, the growth function drops abruptly from exponential $2^m$ to polynomial $O(m^d)$!

#lemma("Sauer\u{2013}Shelah\u{2013}Perles lemma")[
  If $"VC"(cal(H)) <= d < infinity$, then for every $m in NN$,
  $
    tau_cal(H)(m) <= sum_(i = 0)^d binom(m, i).
  $
  In particular, for $m >= d >= 1$, $tau_cal(H)(m) <= (e m / d)^d$.
] <p16-lt-lem-sauer-shelah>

#proof[
  We prove a stronger statement by induction on $m + |cal(H)|$: for any finite set $C$ of size $m$ and any family $cal(F) subset.eq {0, 1}^C$, $|cal(F)| <= |{ A subset.eq C | cal(F) "shatters" A }|$. (Since $cal(H)$ shatters no set of size $> d$, the right-hand side is at most $sum_(i = 0)^d binom(m, i)$.)

  The claim is immediate for the empty family. For $m = 0$ or $|cal(F)| = 1$ with $cal(F)$ nonempty, the empty set is shattered, giving $1 <= 1$. For $m >= 1$, pick $x in C$ and write $C' := C without {x}$. Partition $cal(F)$ into pairs agreeing on $C'$: define $cal(F)_0 := { f|_(C') | f in cal(F) }$ (the projection onto $C'$) and $cal(F)_1 := { g in {0, 1}^(C') | "both extensions of" g "to" C "belong to" cal(F) }$. Clearly $|cal(F)| = |cal(F)_0| + |cal(F)_1|$. By the induction hypothesis on $C'$, $|cal(F)_0|$ is at most the number of subsets of $C'$ shattered by $cal(F)_0$ (every such subset is shattered by $cal(F)$ without using $x$), and $|cal(F)_1|$ is at most the number of subsets $A subset.eq C'$ shattered by $cal(F)_1$. Crucially, if $cal(F)_1$ shatters $A subset.eq C'$, then by definition of $cal(F)_1$ both values $0, 1$ on $x$ occur for *every* pattern on $A$, so $cal(F)$ shatters $A union {x}$! Because subsets not containing $x$ and subsets containing $x$ are disjoint, $|cal(F)| = |cal(F)_0| + |cal(F)_1| <= |{ B subset.eq C | cal(F) "shatters" B }|$.
]

#theorem("Fundamental Theorem of Statistical Learning")[
  Under the usual measurability conditions on the learner and empirical-process suprema (for example, on a countable domain with all subsets measurable), a nonempty hypothesis class $cal(H) subset.eq {0, 1}^cal(X)$ is PAC-learnable and agnostic PAC-learnable if and only if $d := "VC"(cal(H)) < infinity$. In the agnostic model the goal is error within $epsilon$ of the best class error for an arbitrary distribution of labeled examples. For $1 <= d < infinity$ and $epsilon, delta$ bounded above by sufficiently small positive constants, the agnostic sample complexity is $Theta((d + ln(1 / delta)) / epsilon^2)$ (and the realizable sample complexity is $tilde(Theta)((d + ln(1 / delta)) / epsilon)$). A basic Rademacher estimate, valid for $m >= d >= 1$, is $cal(R)_m(cal(H)) := EE_(S, sigma) [sup_(h in cal(H)) frac(1, m) sum_(i=1)^m sigma_i h(x_i)] <= sqrt((2 d ln(e m / d)) / m)$.
] <p16-lt-thm-ftsl>

#proof-sketch[
  *(Upper bounds.)* Symmetrization bounds the expected one-sided uniform deviation of the loss class by twice its Rademacher complexity. For binary predictions under zero-one loss, condition on the labeled sample: signs on examples labeled $1$ can be flipped, and the additive term independent of $h$ has mean zero, so this is the same complexity as that of $cal(H)$. For $m >= d >= 1$, @p16-lt-lem-sauer-shelah and Massart's finite-class lemma (#part-ref(<p11-note-high-dim-prob>, [Part XI, Extended Note 4])) give the displayed bound. Bounded differences gives high-probability uniform convergence. This elementary estimate incurs an extra logarithmic factor; sharper VC entropy bounds give the optimal agnostic sample bound. Matching lower bounds use distributions on shattered sets and distinguishability of noisy labels; see Shalev-Shwartz--Ben-David [18, Chapters 6 and 26].
]

== Boosting (AdaBoost) and Computational Hardness of Learning <p16-lt-sec-boosting>

Does a *weak learner*---achieving accuracy only $1 / 2 + gamma$ slightly above random guessing on every distribution---imply a *strong* PAC learner achieving error $epsilon$? Freund and Schapire's *AdaBoost* proves yes via exponential reweighting (an instantiation of Multiplicative Weights, @tcs-u7-thm-mwu!).

#theorem("AdaBoost exponential training error decay")[
  Given $m$ labeled examples $(x_i, y_i) in cal(X) times {-1, 1}$, suppose at each round $t = 1, dots, T$, a weak learner returns $h_t : cal(X) -> {-1, 1}$ with weighted error $epsilon_t := sum_(i : h_t(x_i) != y_i) D_t(i) <= 1 / 2 - gamma$ under distribution $D_t$, where $D_1$ is uniform and $0 < gamma < 1 / 2$. If $epsilon_t = 0$, stop and return $h_t$, which has zero training error because all current weights are positive. Otherwise, setting $alpha_t := frac(1, 2) ln((1 - epsilon_t) / epsilon_t)$ and updating $D_(t + 1)(i) := D_t(i) exp(- alpha_t y_i h_t(x_i)) / Z_t$ (with normalization $Z_t := sum_i D_t(i) exp(- alpha_t y_i h_t(x_i))$), the combined classifier $H(x) := "sign"(sum_(t=1)^T alpha_t h_t(x))$ (with ties broken arbitrarily) has training error at most
  $
    hat(L)_S(H) <= product_(t=1)^T Z_t = product_(t=1)^T 2 sqrt(epsilon_t (1 - epsilon_t)) <= exp(- 2 gamma^2 T).
  $
] <p16-lt-thm-adaboost>

#proof[
  By unrolling the recursion from $D_1(i) = 1 / m$, $D_(T + 1)(i) = frac(1, m) exp(- y_i f(x_i)) / product_(t=1)^T Z_t$, where $f(x) := sum_(t=1)^T alpha_t h_t(x)$. Whenever $H(x_i) != y_i$, we have $y_i f(x_i) <= 0$, so $bold(1)_[H(x_i) != y_i] <= exp(- y_i f(x_i))$. Summing over $i = 1, dots, m$ and using $sum_i D_(T + 1)(i) = 1$ gives $hat(L)_S(H) <= product_(t=1)^T Z_t$. Finally, since $y_i h_t(x_i) = 1$ on weight $1 - epsilon_t$ and $-1$ on weight $epsilon_t$,
  $
    Z_t = (1 - epsilon_t) e^(- alpha_t) + epsilon_t e^(alpha_t) = 2 sqrt(epsilon_t (1 - epsilon_t)) = sqrt(1 - 4 (1 / 2 - epsilon_t)^2) <= sqrt(1 - 4 gamma^2) <= e^(- 2 gamma^2).
  $
]

Even when the VC dimension is small, *efficient* learning can be computationally impossible. Under the existence of pseudorandom functions from Chapter 8, no polynomial-time algorithm can PAC-learn polynomial-size Boolean circuits: learning a PRF from random examples with useful accuracy would distinguish it from a random function on fresh inputs. For Learning Parities with Noise (LPN) at a fixed noise rate below $1 / 2$ and uniform inputs, exhaustive maximum-likelihood search can learn from $O(n)$ examples at constant confidence. Orthogonality of parity characters, in contrast, gives exponential query lower bounds in the statistical-query model at inverse-polynomial tolerance, even for noiseless parities.

#reference-note[
  PAC learning, VC dimension, Sauer--Shelah, Rademacher complexity, AdaBoost, and SQ/cryptographic hardness follow Shalev-Shwartz--Ben-David, *Understanding Machine Learning* [18, Chapters 3, 6, 10, 26] and Kearns--Vazirani, *An Introduction to Computational Learning Theory*.
]

== Exercises <p16-lt-sec-exercises>

#exercise("VC dimension of halfspaces in R^d")[
  Using Radon's theorem (any $d + 2$ points in $RR^d$ partition into two disjoint subsets whose convex hulls intersect), prove that the class of linear halfspaces $x |-> "sign"(chevron.l w, x chevron.r + b)$ in $RR^d$ has VC dimension exactly $d + 1$.
] <p16-lt-exer-vc-halfspaces>

#exercise("PAC learning of conjunctions")[
  Give a polynomial-time algorithm that PAC-learns the class of monotone conjunctions on $n$ Boolean variables (size $|cal(H)| = 2^n$) using $O((n + ln(1 / delta)) / epsilon)$ samples via @p16-lt-prop-occam.
] <p16-lt-exer-conjunctions>

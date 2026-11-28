#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Analysis of Boolean Functions <p16-note-boolean-fourier>

Part XII Extended Note 2 (#part-ref(<p12-note-additive-comb>, [Additive Combinatorics])) introduced discrete Fourier analysis on cyclic groups $ZZ_N$ to prove Roth's theorem. On the Boolean hypercube ${-1, 1}^n tilde.equiv FF_2^n$, the Fourier--Walsh expansion turns every Boolean function $f : {-1, 1}^n -> {-1, 1}$ into a multilinear polynomial whose coefficients govern sensitivity, noise stability, social-choice paradoxes, learning algorithms, and optimal PCP inapproximability.

== Fourier--Walsh Expansion, Parseval, and Influence <p16-bf-sec-fourier>

Equip the space of functions $f : {-1, 1}^n -> RR$ with the uniform inner product $chevron.l f, g chevron.r := EE_(x <--_R {-1, 1}^n) [f(x) g(x)] = 2^(-n) sum_(x in {-1, 1}^n) f(x) g(x)$ and $L^p$-norm $||f||_p := (EE[|f(x)|^p])^(1 / p)$.

#definition("Parity characters and Fourier\u{2013}Walsh expansion")[
  For each subset $S subset.eq [n] := {1, dots, n}$, the *parity character* $chi_S : {-1, 1}^n -> {-1, 1}$ is $chi_S(x) := product_(i in S) x_i$ (with $chi_emptyset equiv 1$). The *Fourier coefficient* of $f : {-1, 1}^n -> RR$ at $S$ is
  $
    hat(f)(S) := chevron.l f, chi_S chevron.r = EE_(x <--_R {-1, 1}^n) [f(x) chi_S(x)].
  $
] <p16-bf-def-fourier>

#proposition("Orthonormality, Plancherel, and Parseval")[
  The $2^n$ characters ${chi_S | S subset.eq [n]}$ form an orthonormal basis of $L^2({-1, 1}^n)$: $chevron.l chi_S, chi_T chevron.r = delta_(S, T)$. Consequently every $f : {-1, 1}^n -> RR$ has the unique multilinear representation $f(x) = sum_(S subset.eq [n]) hat(f)(S) chi_S(x)$, and for all $f, g : {-1, 1}^n -> RR$:
  $
    chevron.l f, g chevron.r = sum_(S subset.eq [n]) hat(f)(S) hat(g)(S), quad "Var"(f) = sum_(S != emptyset) hat(f)(S)^2.
  $
  If $f : {-1, 1}^n -> {-1, 1}$ is Boolean-valued, then $sum_(S subset.eq [n]) hat(f)(S)^2 = 1$.
] <p16-bf-prop-parseval>

#proof[
  For any $S, T subset.eq [n]$, $chi_S(x) chi_T(x) = chi_(S Delta T)(x)$ (symmetric difference). Because coordinates $x_i$ are independent with $EE[x_i] = 0$, $EE[chi_R(x)] = product_(i in R) EE[x_i]$ equals $1$ if $R = emptyset$ and $0$ otherwise. Thus ${chi_S}$ is an orthonormal set of size $2^n = dim RR^({-1, 1}^n)$, hence an orthonormal basis, giving Plancherel's identity directly. Since $EE[f] = hat(f)(emptyset)$, $"Var"(f) = EE[f^2] - EE[f]^2 = sum_(S != emptyset) hat(f)(S)^2$.
]

#definition("Coordinate influence and total influence")[
  For $f : {-1, 1}^n -> {-1, 1}$ and $i in [n]$, the *influence* of coordinate $i$ on $f$ is
  $
    "Inf"_i[f] := "Pr"_(x <--_R {-1, 1}^n) [f(x) != f(x^(plus.o i))],
  $
  where $x^(plus.o i)$ flips the $i$-th bit of $x$. The *total influence* (average sensitivity) is $bold(I)[f] := sum_(i=1)^n "Inf"_i[f]$.
] <p16-bf-def-influence>

#proposition("Fourier formula for influence and Poincar\u{00E9} inequality")[
  For every $f : {-1, 1}^n -> {-1, 1}$ and every $i in [n]$,
  $
    "Inf"_i[f] = sum_(S : i in S) hat(f)(S)^2, quad bold(I)[f] = sum_(S subset.eq [n]) |S| hat(f)(S)^2 >= "Var"(f).
  $
] <p16-bf-prop-poincare>

#proof[
  Define the $i$-th discrete derivative $D_i f(x) := (f(x^(i -> 1)) - f(x^(i -> -1))) / 2 = sum_(S : i in S) hat(f)(S) chi_(S without {i})(x)$. For Boolean $f$, $D_i f(x) in {-1, 0, 1}$ and $(D_i f(x))^2 = bold(1)_[f(x) != f(x^(plus.o i))]$. Applying Parseval to $D_i f$ yields $"Inf"_i[f] = EE[(D_i f)^2] = sum_(S : i in S) hat(f)(S)^2$. Summing over $i = 1, dots, n$ counts each $S$ exactly $|S|$ times, giving $bold(I)[f] = sum_S |S| hat(f)(S)^2 >= sum_(S != emptyset) hat(f)(S)^2 = "Var"(f)$.
]

== Noise Stability, Hypercontractivity, and KKL <p16-bf-sec-hypercontractivity>

For $rho in [-1, 1]$ and $x in {-1, 1}^n$, write $y tilde N_rho(x)$ for a *$rho$-correlated* string obtained by setting each coordinate $y_i = x_i$ with probability $(1 + rho) / 2$ and $y_i = -x_i$ with probability $(1 - rho) / 2$ independently (so $EE[x_i y_i] = rho$).

#definition("Noise operator and noise stability")[
  The *Bonami--Beckner noise operator* $(T_rho f)(x) := EE_(y tilde N_rho(x))[f(y)]$ acts diagonally on Fourier characters by $T_rho chi_S = rho^(|S|) chi_S$. The *noise stability* of $f$ at correlation $rho$ is
  $
    "Stab"_rho[f] := chevron.l f, T_rho f chevron.r = EE_(x, y tilde N_rho(x))[f(x) f(y)] = sum_(S subset.eq [n]) rho^(|S|) hat(f)(S)^2.
  $
] <p16-bf-def-noise>

The central analytic inequality on the Boolean cube states that the noise operator can control a higher norm of the smoothed function by a lower norm of the original function.

#theorem("Bonami\u{2013}Beckner hypercontractivity theorem")[
For every $f : {-1, 1}^n -> RR$, every $1 <= p <= q < infinity$ with $q > 1$, and every $0 <= rho <= sqrt((p - 1) / (q - 1))$,
  $
    ||T_rho f||_q <= ||f||_p.
  $
For $p = q = 1$, $T_rho$ is an $L^1$ contraction for all $rho in [0, 1]$ by Jensen's inequality and the uniform marginal of $y$. In particular, for every degree-$d$ polynomial $f : {-1, 1}^n -> RR$, $||f||_4 <= 3^(d / 2) ||f||_2$ (Bonami lemma).
] <p16-bf-thm-hypercontractivity>

#proof-sketch[
  By submultiplicativity of operator norms under times.o products ($T_rho = (T_rho^((1)))^(times.o n)$), the $n$-variable inequality reduces immediately by induction on $n$ (and Minkowski's integral inequality) to the $1$-bit base case $n = 1$: for $f(x) = a + b x$ ($x in {-1, 1}$), $(EE[|a + rho b x|^q])^(1 / q) <= (EE[|a + b x|^p])^(1 / p)$ whenever $rho <= sqrt((p - 1) / (q - 1))$. For the special case $p = 2, q = 4, rho = 1 / sqrt(3)$, the $1$-bit check is elementary algebra: $EE[(a + (b / sqrt(3)) x)^4] = a^4 + 2 a^2 b^2 + b^4 / 9 <= a^4 + 2 a^2 b^2 + b^4 = (EE[(a + b x)^2])^2$! Applying this to $T_(1 / sqrt(3)) g$ where $g = sum_(|S| <= d) 3^(|S| / 2) hat(f)(S) chi_S$ gives $||f||_4 <= ||g||_2 <= 3^(d / 2) ||f||_2$. See O'Donnell [15, Chapter 9].
]

Hypercontractivity unlocks the landmark theorems of Boolean function analysis:
- *Kahn--Kalai--Linial (KKL) Theorem (1988):* Every Boolean function $f : {-1, 1}^n -> {-1, 1}$ has a coordinate of influence at least $Omega("Var"(f) dot.c (log n) / n)$---improving the trivial $"Var"(f) / n$ bound of @p16-bf-prop-poincare by a $log n$ factor! (Proved by applying hypercontractivity to $D_i f$ to show small influences force high Fourier weight on large $|S|$.)
- *Friedgut's Junta Theorem (1998):* Any Boolean function with bounded total influence $bold(I)[f] <= K$ is $epsilon$-close (under normalized Hamming distance) to a function depending on at most $2^(O(K / epsilon))$ coordinates (*junta*).
- *Majority Is Stablest (Mossel--O'Donnell--Oleszkiewicz 2005):* For fixed $rho in (0, 1)$, balanced Boolean functions with vanishing maximum influence ($max_i "Inf"_i[f] -> 0$) satisfy $"Stab"_rho[f] <= 1 - (2 / pi) arccos(rho) + o(1)$. Majority on a growing odd number of bits asymptotically attains the bound. The proof uses the *Invariance Principle* (replacing Boolean inputs by Gaussians); the theorem underlies the optimality of Goemans--Williamson's $alpha_("GW")$ (@tcs-u7-thm-gw) for MAX-CUT under the Unique Games Conjecture.

== Arrow's Impossibility Theorem via Fourier Analysis <p16-bf-sec-arrow>

To illustrate the elegance of Boolean Fourier analysis, we give Kalai's $10$-line Fourier proof of Kenneth Arrow's celebrated impossibility theorem in social choice theory.

#theorem("Arrow's theorem (Kalai's Fourier proof)")[
  Consider $n$ voters ranking $3$ candidates $A, B, C$, with each pairwise election ($A$ vs. $B$, $B$ vs. $C$, $C$ vs. $A$) aggregated by the same unanimous Boolean function $f : {-1, 1}^n -> {-1, 1}$ (meaning $f(1^n) = 1$ and $f(-1^n) = -1$). If $f$ never produces a Condorcet cycle (i.e., the three pairwise outcomes are always transitive whenever every voter's individual ranking is transitive), then $f$ must be a *dictatorship*: $f(x) = x_i$ for some fixed voter $i in [n]$.
] <p16-bf-thm-arrow>

#proof[
  Choose each voter's strict ranking uniformly and independently from the $6$ permutations of ${A, B, C}$, producing three correlated input vectors $x, y, z in {-1, 1}^n$ (for $A > B$, $B > C$, $C > A$). For any single voter $i$, $(x_i, y_i, z_i)$ is uniform on the $6$ non-constant triples in ${-1, 1}^3 without {(1, 1, 1), (-1, -1, -1)}$, so the pairwise correlation of any two of $(x_i, y_i, z_i)$ is $EE[x_i y_i] = EE[y_i z_i] = EE[z_i x_i] = -1 / 3$!

  The society avoids a Condorcet cycle (all three outcomes equal) with probability
  $
    "Pr"["NAE"(f(x), f(y), f(z)) = 1] = frac(3, 4) - frac(1, 4) (EE[f(x) f(y)] + EE[f(y) f(z)] + EE[f(z) f(x)]) = frac(3, 4) - frac(3, 4) "Stab"_(-1 / 3)[f],
  $
  since $"NAE"(a, b, c) := (3 - a b - b c - c a) / 4$ equals $1$ unless $a = b = c$. Expanding $"Stab"_(-1 / 3)[f] = sum_S (-1 / 3)^(|S|) hat(f)(S)^2$:
  $
    "Pr"["transitive"] = frac(3, 4) - frac(3, 4) sum_(S subset.eq [n]) (-1 / 3)^(|S|) hat(f)(S)^2.
  $
  Because $sum_S hat(f)(S)^2 = 1$ and $(-1 / 3)^(|S|) >= -1 / 3$ with *strict* inequality whenever $|S| != 1$, we have $"Stab"_(-1 / 3)[f] >= -1 / 3$, with equality *if and only if* $hat(f)(S) = 0$ for every $|S| != 1$! Thus $"Pr"["transitive"] = 1$ forces $f(x) = sum_(i=1)^n hat(f)({i}) x_i$ to be a linear Boolean function. Since $f(x) in {-1, 1}$ everywhere and $f(1^n) = 1$, flipping only coordinate $i$ from $1^n$ gives $1 - 2 hat(f)({i}) in {-1, 1}$, so each coefficient is $0$ or $1$. Their sum is $1$, so there is exactly one nonzero coefficient $hat(f)({i}) = 1$, i.e., $f(x) = x_i$.
]

#reference-note[
  Fourier--Walsh analysis, influence, hypercontractivity, KKL, Friedgut's junta theorem, Majority Is Stablest, and Kalai's proof of Arrow's theorem follow Ryan O'Donnell, *Analysis of Boolean Functions* [15, Chapters 1, 2, 9, 10, 11].
]

== Exercises <p16-bf-sec-exercises>

#exercise("Fourier spectrum of Majority on 3 bits")[
  Compute all Fourier coefficients $hat("Maj"_3)(S)$, the total influence $bold(I)["Maj"_3]$, and the Condorcet-transitivity probability of $"Maj"_3$ under @p16-bf-thm-arrow.
] <p16-bf-exer-maj3>

#exercise("BLR linearity test via Fourier analysis")[
  Given $f : FF_2^n -> {-1, 1}$, show that $"Pr"_(x, y)[f(x) f(y) = f(x xor y)] = frac(1, 2) + frac(1, 2) sum_S hat(f)(S)^3 <= frac(1, 2) + frac(1, 2) max_S hat(f)(S)$. Deduce that if $f$ passes the Blum--Luby--Rubinfeld (BLR) linearity test with probability $1 - epsilon$, then $f$ agrees with some parity character $chi_S$ on at least a $1 - epsilon$ fraction of inputs (the core building block of Hadamard PCPs in Chapter 6).
] <p16-bf-exer-blr>

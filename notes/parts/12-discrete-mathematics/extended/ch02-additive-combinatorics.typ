#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/template.typ": pdf-math-align, pdf-math-break
#import "/notes/common/tables.typ": data-table

= Additive Combinatorics and Fourier Analysis on Finite Abelian Groups <p12-note-additive-comb>

Core Chapters 1--5 study exact enumeration, extremal bounds, and probabilistic methods (@dm-c-chapter, @dm-e-chapter, @dm-p-chapter). *Additive combinatorics* asks what happens when additive structure interacts with size and randomness: if a finite subset $A$ of an abelian group $G$ has small sumset $A + A$, must $A$ resemble an arithmetic progression or subgroup? Conversely, must every dense subset of ${1, dots, N}$ contain a $3$-term arithmetic progression? Two sharp engines drive the field---*sumset calculus* (Ruzsa's triangle inequality and Pl#("\u{00FC}")nnecke--Ruzsa) and *discrete Fourier analysis on finite abelian groups* (#note-ref(<p7-note-abstract-harmonic>, [Part VII Extended Note 4])), complemented by the algebraic *polynomial method*.

== Sumsets, Ruzsa Distance, and Additive Energy <p12-ac-sec-sumsets>

#definition("Sumsets, doubling constant, and additive energy")[
  Let $G$ be an abelian group and $A, B subset.eq G$ nonempty finite subsets.
  + Their *sumset* and *difference set* are $A + B := {a + b : a in A, b in B}$ and $A - B := {a - b : a in A, b in B}$. The *doubling constant* of $A$ is $K(A) := |A + A| slash |A|$.
  + The *additive energy* between $A$ and $B$ is the number of additive quadruples
    $
      E(A, B) := |{(a_1, a_2, b_1, b_2) in A^2 times B^2 : a_1 + b_1 = a_2 + b_2}| = sum_(x in G) r_(A + B)(x)^2,
    $
    where $r_(A + B)(x) := |{(a, b) in A times B : a + b = x}|$ is the representation function.
] <p12-ac-def-sumsets>

#lemma("Cauchy\u{2013}Schwarz energy bound and Ruzsa triangle inequality")[
  For any nonempty finite subsets $A, B, C$ of an abelian group $G$:
  + *(Energy--sumset bound)* $|A|^2 |B|^2 slash |A + B| <= E(A, B) <= |A| |B| min(|A|, |B|)$.
  + *(Ruzsa triangle inequality)* $|A| dot |B - C| <= |A - B| dot |A - C|$.
] <p12-ac-lem-ruzsa>

#proof[
  + Because $sum_(x in A + B) r_(A + B)(x) = |A| |B|$, Cauchy--Schwarz gives $|A|^2 |B|^2 = (sum_(x in A + B) r_(A + B)(x))^2 <= |A + B| sum_x r_(A + B)(x)^2 = |A + B| E(A, B)$. The upper bound follows from $r_(A + B)(x) <= min(|A|, |B|)$.
  + For each $d in B - C$, fix one representative pair $(b(d), c(d)) in B times C$ with $b(d) - c(d) = d$. Define $Phi : A times (B - C) -> (A - B) times (A - C)$ by
    $
      Phi(a, d) := (a - b(d), a - c(d)).
    $
    The map $Phi$ is injective: given $(u, v) = Phi(a, d)$, subtracting gives $v - u = b(d) - c(d) = d$, which uniquely recovers $d$, hence $b(d)$, and then $a = u + b(d)$. Counting elements yields $|A| |B - C| <= |A - B| |A - C|$.
] <p12-ac-proof-ruzsa>

#theorem("Pl\u{00FC}nnecke\u{2013}Ruzsa inequality (Petridis's proof)")[
  If $A, B subset.eq G$ are finite nonempty sets with $|A + B| <= K |A|$, then:
  + *(Petridis's lemma)* There exists a nonempty subset $X subset.eq A$ such that $|X + B + C| <= K |X + C|$ for *every* finite set $C subset.eq G$.
   + *(Pl#("\u{00FC}")nnecke--Ruzsa bound)* For all integers $m, n >= 0$, $|m B - n B| <= K^(m + n) |A|$ (where $m B$ is the $m$-fold sumset and $0 B = {0}$).
] <p12-ac-thm-plunnecke>

#proof[
  Choose a nonempty subset $X subset.eq A$ minimizing the ratio $K' := |X + B| slash |X| <= K$. We prove $|X + B + C| <= K' |X + C|$ by induction on $|C|$. For $|C| = 1$ this is the definition of $K'$. For the inductive step, write $C = C' union {c}$ with $c in.not C'$, and set $Z := {x in X : x + c in X + C'}$. Then $X + C = (X + C') union.dot ((X without Z) + {c})$, so $|X + C| = |X + C'| + |X| - |Z|$. Similarly, every element of $Z + B + {c}$ already lies in $X + B + C'$, so
  $
    |X + B + C| #pdf-math-align <= |X + B + C'| + |(X + B) without (Z + B)| #pdf-math-break
    #pdf-math-align = |X + B + C'| + |X + B| - |Z + B|.
  $
  By minimality of $K'$ (for $Z != emptyset$, and trivially for $Z = emptyset$), $|Z + B| >= K' |Z|$, while $|X + B| = K' |X|$ and by induction $|X + B + C'| <= K' |X + C'|$. Substituting yields $|X + B + C| <= K' (|X + C'| + |X| - |Z|) = K' |X + C|$.
  Iterating Petridis's lemma $k$ times with $C = (k - 1) B$ gives $|X + k B| <= K^k |X|$. Applying @p12-ac-lem-ruzsa to $(-X, m B, n B)$ yields $|X| |m B - n B| <= |X + m B| |X + n B| <= K^(m + n) |X|^2$, and dividing by $|X|$ (with $|X| <= |A|$) gives $|m B - n B| <= K^(m + n) |A|$.
] <p12-ac-proof-plunnecke>

== Discrete Fourier Analysis and Roth's Theorem on 3-Term Progressions <p12-ac-sec-roth>

On a finite abelian group $G$ of order $N = |G|$, the Pontryagin dual $hat(G) = op("Hom")(G, SS^1)$ has $|hat(G)| = N$ (#note-ref(<p7-note-abstract-harmonic>, [Part VII Extended Note 4])). Define the unnormalized Fourier transform $hat(f)(chi) := sum_(x in G) f(x) overline(chi(x))$.

#proposition("Fourier identities for sumsets and 3-term arithmetic progressions")[
  For functions $f, g : G -> CC$ on a finite abelian group $G$ of order $N$:
  + *(Parseval and $L^4$ energy identity)* $sum_(chi in hat(G)) |hat(f)(chi)|^2 = N sum_(x in G) |f(x)|^2$, and for $A subset.eq G$,
    $
      E(A, A) = 1 / N sum_(chi in hat(G)) |hat(bold(1)_A)(chi)|^4.
    $
  + *(3-AP count formula)* If $N$ is odd (so $x |-> 2 x$ is an automorphism of $G$), the number of solutions $(x, y, z) in A^3$ to $x + z = 2 y$ is
    $
      T_3 (A) := |{(x, y, z) in A^3 : x + z = 2 y}| = 1 / N sum_(chi in hat(G)) hat(bold(1)_A)(chi)^2 hat(bold(1)_A)(chi^(-2)).
    $
] <p12-ac-prop-fourier-3ap>

#proof[
  By character orthogonality, $N^(-1) sum_(chi in hat(G)) chi(u) = bold(1)_(u = 0)$. In particular, expanding $sum_chi |hat(f)(chi)|^2$ and applying this identity to every difference $x-y$ proves Parseval. For the progression count,
  $
    1 / N sum_(chi in hat(G)) hat(bold(1)_A)(chi)^2 hat(bold(1)_A)(chi^(-2)) = sum_(x, y, z in A) 1 / N sum_(chi in hat(G)) overline(chi(x + z - 2 y)) = sum_(x, y, z in A) bold(1)_(x + z = 2 y) = T_3 (A).
  $
  Similarly, $N^(-1) sum_chi |hat(bold(1)_A)(chi)|^4 = sum_(a_1, a_2, a_3, a_4 in A) N^(-1) sum_chi chi(a_1 + a_2 - a_3 - a_4) = E(A, A)$.
] <p12-ac-proof-fourier-3ap>

#theorem([Meshulam's theorem ($FF_3^n$ model) and Roth's theorem in ${1, dots, N}$])[
  + *(Finite-field Roth / Meshulam bound)* If $n >= 1$ and $A subset.eq FF_3^n$ contains no nontrivial $3$-term arithmetic progression ($x + z = 2 y$ with $x, y, z$ distinct), then
    $
      |A| <= 2 dot 3^n / n.
    $
  + *(Roth's theorem)* Every subset $A subset.eq {1, dots, N}$ containing no nontrivial $3$-term arithmetic progression satisfies $|A| = O(N slash log log N)$ (hence every set of positive upper density contains a $3$-AP).
] <p12-ac-thm-roth>

#proof[
  We give the complete Fourier *density increment* proof of Meshulam's bound (Roth's theorem in ${1, dots, N}$ executes the same argument on cyclic progressions instead of affine subspaces). Let $alpha := |A| slash 3^n$ and $G = FF_3^n$, where $chi^(-2) = chi$ since $3 chi = 0$. Since $A$ has no nontrivial $3$-AP, $T_3 (A) = |A| = alpha dot 3^n$. Splitting the trivial character $chi = 1$ (which contributes $|A|^3 slash 3^n = alpha^3 3^(2 n)$) in @p12-ac-prop-fourier-3ap gives
  $
    alpha^3 3^(2 n) - alpha 3^n <= sum_(chi != 1) |hat(bold(1)_A)(chi)|^3 <= (max_(chi != 1) |hat(bold(1)_A)(chi)|) sum_(chi != 1) |hat(bold(1)_A)(chi)|^2.
  $
  By Parseval, $sum_(chi != 1) |hat(bold(1)_A)(chi)|^2 = alpha (1 - alpha) 3^(2 n)$. If $0 < alpha < 1$ and $alpha^2 > 3^(-n)$, there is a nontrivial character $chi_0$ with
  $ |hat(bold(1)_A)(chi_0)| slash 3^n >= (alpha^2 - 3^(-n)) slash (1 - alpha). $
  Let $H := ker(chi_0)$, with cosets $H_0, H_1, H_2$ on which $chi_0$ takes the cube roots of unity $1, omega, omega^2$. For $delta_j := |A inter H_j| slash |H| - alpha$ we have $sum_j delta_j = 0$. If $M := max_j delta_j$, then
  $ |delta_0 + omega delta_1 + omega^2 delta_2| <= sum_j (M - delta_j) = 3 M, $
  by subtracting $M$ from each deviation inside the absolute value. The left side is $|hat(bold(1)_A)(chi_0)| slash |H|$, so some coset has density at least $alpha + (alpha^2 - 3^(-n)) slash (1 - alpha)$.

  Now induct on $n$. For $n = 1, 2$ the bound is automatic. For $n >= 3$, if $alpha > 2 slash n$, then $alpha < 1$ since the full space contains a nontrivial progression, and $3^(-n) < 2 slash (n(n - 1))$ implies
  $ (alpha^2 - 3^(-n)) slash (1 - alpha) > 2 slash (n(n - 1)). $
  Thus the chosen coset, an affine copy of $FF_3^(n - 1)$, contains a progression-free set of density greater than $2 slash (n - 1)$, contradicting the induction hypothesis.
] <p12-ac-proof-roth>

== The Polynomial Method: Combinatorial Nullstellensatz and Chevalley--Warning <p12-ac-sec-poly>

Many additive theorems resist Fourier analysis in small characteristic yet collapse in lines before polynomial degree bounds.

#theorem("Alon's Combinatorial Nullstellensatz")[
  Let $FF$ be a field and $f in FF[x_1, dots, x_n]$ a polynomial of total degree $deg(f) = sum_(i = 1)^n t_i$ ($t_i in NN$) whose monomial $x_1^(t_1) dots.c x_n^(t_n)$ has a nonzero coefficient. If $S_1, dots, S_n subset.eq FF$ are finite sets with $|S_i| > t_i$ for all $i$, then there exists $(s_1, dots, s_n) in S_1 times dots.c times S_n$ such that $f(s_1, dots, s_n) != 0$.
] <p12-ac-thm-nullstellensatz>

#proof[
  We induct on $deg(f)$ (or reduce modulo $g_i (x_i) := product_(s in S_i) (x_i - s)$). Suppose for contradiction that $f$ vanishes on $S_1 times dots.c times S_n$. For each $i$, repeatedly replace every occurrence of $x_i^(|S_i|)$ in $f$ by the lower-degree polynomial $x_i^(|S_i|) - g_i (x_i)$ until obtaining a polynomial $overline(f)$ with $deg_(x_i)(overline(f)) < |S_i|$ for all $i$. This reduction leaves values on $S_1 times dots.c times S_n$ unchanged and never alters any monomial of total degree $deg(f)$ whose $x_i$-degree is already $< |S_i|$, so the coefficient of $x_1^(t_1) dots.c x_n^(t_n)$ in $overline(f)$ remains nonzero. Yet a polynomial with $deg_(x_i)(overline(f)) < |S_i|$ vanishing on $S_1 times dots.c times S_n$ must be identically zero (by induction on $n$, viewing $overline(f)$ as a polynomial in $x_n$ of degree $< |S_n|$ with $|S_n|$ roots), a contradiction.
] <p12-ac-proof-nullstellensatz>

#corollary("Cauchy\u{2013}Davenport theorem")[
  For any prime $p$ and nonempty subsets $A, B subset.eq FF_p$,
  $
    |A + B| >= min(p, |A| + |B| - 1).
  $
] <p12-ac-cor-cauchy-davenport>

#proof[
  If $|A| + |B| > p$, then for every $g in FF_p$ the sets $A$ and $g - B$ have $|A| + |g - B| > p$, so they intersect and $A + B = FF_p$. Suppose $|A| + |B| <= p$ and, for contradiction, $|A + B| <= |A| + |B| - 2$. Enlarge $A + B$ to a subset $C subset.eq FF_p$ of size $|C| = |A| + |B| - 2$, and set $f(x, y) := product_(c in C) (x + y - c)$. Then $deg(f) = |A| + |B| - 2 = (|A| - 1) + (|B| - 1)$, and the coefficient of $x^(|A| - 1) y^(|B| - 1)$ in $f$ is $binom(|A| + |B| - 2, |A| - 1)$, which is nonzero in $FF_p$ because $|A| + |B| - 2 < p$. By @p12-ac-thm-nullstellensatz, there exists $(a, b) in A times B$ with $f(a, b) != 0$, contradicting $a + b in A + B subset.eq C$.
] <p12-ac-proof-cauchy-davenport>

== Exercises <p12-ac-sec-exercises>

#exercise("Ruzsa distance satisfies the triangle inequality")[
  Define the Ruzsa distance $d(A, B) := log(|A - B| slash sqrt(|A| |B|))$. Deduce from @p12-ac-lem-ruzsa that $d(A, C) <= d(A, B) + d(B, C)$, and show that $d(A, A) = 0$ iff $A$ is a coset of a finite subgroup of $G$.
] <p12-ac-ex-ruzsa-dist>

#exercise("Additive energy of an arithmetic progression vs. a Sidon set")[
  A subset $A subset.eq G$ is a *Sidon set* if all pairwise sums $a_1 + a_2$ ($a_1 <= a_2$) are distinct. Compute $E(A, A)$ for a Sidon set of size $m$ and compare with $E(P, P) = Theta(m^3)$ for an arithmetic progression $P = {1, dots, m}$.
] <p12-ac-ex-sidon>

#exercise("Chevalley\u{2013}Warning theorem via Combinatorial Nullstellensatz")[
  Let $f_1, dots, f_r in FF_p [x_1, dots, x_n]$ satisfy $sum_(j = 1)^r deg(f_j) < n$ and $f_j (0) = 0$ for all $j$. Apply @p12-ac-thm-nullstellensatz (or the sum $sum_(x in FF_p^n) product_j (1 - f_j (x)^(p - 1))$) to prove that the common zero set has cardinality divisible by $p$, hence contains a nonzero solution.
] <p12-ac-ex-chevalley>

#exercise("Erd\u{0151}s\u{2013}Ginzburg\u{2013}Ziv zero-sum theorem")[
  Using @p12-ac-cor-cauchy-davenport (or Chevalley--Warning), show that among any $2 p - 1$ integers ($p$ prime), some $p$ of them have sum divisible by $p$.
] <p12-ac-ex-egz>

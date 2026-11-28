#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Communication and Query Complexity <p16-note-comm-query>

Proving unconditional lower bounds for general Turing machines or Boolean circuits remains notoriously open. In *communication complexity* (measuring bits exchanged between two parties holding split inputs) and *query complexity* (measuring oracle queries to input bits), however, we can prove *tight, unconditional* lower bounds using linear algebra, combinatorics, and spectral graph theory---which in turn yield lower bounds for streaming algorithms (Chapter 7), circuit depth, and data structures.

== Deterministic Communication Complexity: Rectangles, Fooling Sets, and Log-Rank <p16-cq-sec-comm>

#definition("Two-party deterministic communication complexity")[
  Given $f : cal(X) times cal(Y) -> {0, 1}$, Alice receives $x in cal(X)$ and Bob receives $y in cal(Y)$. A *deterministic communication protocol* $Pi$ is a binary tree whose internal nodes specify whether Alice or Bob speaks next (sending $1$ bit as a function of their private input) and whose leaves output $0$ or $1$. The *cost* of $Pi$ is its tree depth (worst-case number of bits exchanged), and the *deterministic communication complexity* $D(f)$ is the minimum cost of a protocol computing $f$.
] <p16-cq-def-comm>

A *combinatorial rectangle* is a Cartesian product $A times B subset.eq cal(X) times cal(Y)$; it is *$f$-monochromatic* if $f$ is constant on $A times B$. By induction on protocol depth, the set of input pairs $(x, y)$ reaching any leaf $ell$ of a protocol $Pi$ is a monochromatic combinatorial rectangle! Thus a protocol of cost $c$ partitions $cal(X) times cal(Y)$ into at most $2^c$ monochromatic rectangles.

#theorem("Fooling-set and log-rank lower bounds")[
  For finite input sets $cal(X)$ and $cal(Y)$, let $M_f in {0, 1}^(|cal(X)| times |cal(Y)|)$ be the communication matrix $(M_f)_(x, y) = f(x, y)$.
  + *(Fooling-set bound)* If $S = {(x_1, y_1), dots, (x_k, y_k)} subset.eq cal(X) times cal(Y)$ satisfies $f(x_i, y_i) = b$ for all $i$ and for every $i != j$ either $f(x_i, y_j) != b$ or $f(x_j, y_i) != b$, then $D(f) >= log_2 k$.
  + *(Rank bound)* Over any field $FF$, if $M_f$ is nonzero then $D(f) >= log_2 "rank"_FF(M_f)$.
] <p16-cq-thm-comm-lb>

#proof[
  *(Fooling set).* No two distinct pairs $(x_i, y_i), (x_j, y_j) in S$ can lie in the same monochromatic rectangle $A times B$, because $(x_i, y_i), (x_j, y_j) in A times B$ forces $(x_i, y_j), (x_j, y_i) in A times B$ as well, contradicting that at least one of those cross-pairs disagrees with $b$. Hence the protocol has at least $k$ leaves, giving $2^(D(f)) >= k$.
  *(Rank bound).* Let $R_1, dots, R_L$ ($L <= 2^(D(f))$) be the $1$-monochromatic leaf rectangles of an optimal protocol. Each $R_ell = A_ell times B_ell$ has characteristic matrix $bold(1)_(A_ell) bold(1)_(B_ell)^T$ of rank $1$, and since the $1$-rectangles partition $f^(-1)(1)$, $M_f = sum_(ell = 1)^L bold(1)_(A_ell) bold(1)_(B_ell)^T$. By subadditivity of matrix rank, $"rank"_FF(M_f) <= L <= 2^(D(f))$.
]

For $n >= 1$, Equality $"EQ"_n(x, y) = bold(1)_[x = y]$ and Set Disjointness $"DISJ"_n(x, y) = bold(1)_[x inter y = emptyset]$ both have $D(f) = n + 1$ in this leaf-output convention. Equality has the identity matrix; for Disjointness, complement the column indices to obtain the inclusion matrix $bold(1)_[x subset.eq y]$, triangular with ones on the diagonal in an ordering extending inclusion. Thus each function requires at least $2^n$ one-leaves by the rank argument and at least one zero-leaf. Conversely, Alice can send her input and Bob can send the answer.

== Randomized Communication Complexity and Discrepancy <p16-cq-sec-rand-comm>

With shared randomness, Equality drops drastically from $n$ bits to $O(1)$ bits (Alice and Bob pick $r <--_R FF_2^n$ and compare $chevron.l x, r chevron.r$ with $chevron.l y, r chevron.r$). Yet *Inner Product* $"IP"_n(x, y) := chevron.l x, y chevron.r mod 2$ and *Disjointness* $"DISJ"_n$ remain $Omega(n)$ even for randomized protocols! With public coins and worst-case communication cost, *Yao's Minimax Principle* states that the randomized communication complexity $R_epsilon(f)$ (error $<= epsilon$) equals $max_mu D_epsilon^mu(f)$, the minimum cost of a deterministic protocol erring with probability $<= epsilon$ under a hard input distribution $mu$.

#theorem("Discrepancy lower bound and Lindsey's lemma for Inner Product")[
  For any $f : {0, 1}^n times {0, 1}^n -> {-1, 1}$, define the uniform *discrepancy* $"disc"(f) := max_(A, B subset.eq {0, 1}^n) 2^(-2 n) |sum_(x in A, y in B) f(x, y)|$. Then every randomized protocol computing $f$ with error $<= 1 / 2 - gamma$ satisfies $R_(1 / 2 - gamma)(f) >= log_2(2 gamma / "disc"(f))$. For Inner Product $f(x, y) = (-1)^(chevron.l x, y chevron.r)$, $"disc"("IP"_n) <= 2^(-n / 2)$, yielding $R_(1 / 3)("IP"_n) >= n / 2 - O(1)$.
] <p16-cq-thm-discrepancy>

#proof[
  By Yao's principle, let $Pi$ be a deterministic protocol of cost $c$ achieving error $<= 1 / 2 - gamma$ under the uniform distribution $U$, partitioning ${0, 1}^n times {0, 1}^n$ into $L <= 2^c$ leaf rectangles $R_ell$ labeled $sigma_ell in {-1, 1}$. Then
  $
    2 gamma <= EE[Pi(x, y) f(x, y)] = sum_(ell = 1)^L sigma_ell dot.c 2^(-2 n) sum_((x, y) in R_ell) f(x, y) <= L dot.c "disc"(f) <= 2^c dot.c "disc"(f),
  $
  giving $c >= log_2(2 gamma / "disc"(f))$. For $f(x, y) = (-1)^(chevron.l x, y chevron.r)$, the $2^n times 2^n$ Hadamard matrix $H_(x, y) = (-1)^(chevron.l x, y chevron.r)$ satisfies $H^T H = 2^n I$, so its spectral norm is $||H||_2 = 2^(n / 2)$. By Cauchy--Schwarz (Lindsey's lemma),
  $
    |sum_(x in A, y in B) H_(x, y)| = |bold(1)_A^T H bold(1)_B| <= ||bold(1)_A||_2 ||H||_2 ||bold(1)_B||_2 = sqrt(|A| |B|) dot.c 2^(n / 2) <= 2^(3 n / 2),
  $
  so $"disc"("IP"_n) <= 2^(-n / 2)$ and $R_(1 / 3)("IP"_n) >= log_2((1 / 3) 2^(n / 2)) = n / 2 - O(1)$.
]

== Query Complexity and Huang's Proof of the Sensitivity Conjecture <p16-cq-sec-sensitivity>

For a Boolean function $f : {0, 1}^n -> {0, 1}$, the *deterministic query complexity* (decision tree depth) $D(f)$, the *certificate complexity* $C(f)$, the *block sensitivity* $"bs"(f)$, the *real polynomial degree* $deg(f)$ (as a multilinear polynomial on ${-1, 1}^n$), and the *quantum query complexity* $Q(f)$ were long known to be polynomially related to one another---with one famous holdout: the *sensitivity* $s(f) := max_(x in {0, 1}^n) |{ i in [n] | f(x) != f(x^(plus.o i)) }|$. In 2019, Hao Huang resolved the 30-year-old Sensitivity Conjecture in two pages using eigenvalues of a signed hypercube.

#theorem("Huang's Sensitivity Theorem (2019)")[
  + *(Hypercube induced subgraph lemma)* For $n >= 1$, every induced subgraph $H$ of the $n$-dimensional hypercube $Q_n$ on $2^(n - 1) + 1$ vertices has maximum degree $Delta(H) >= sqrt(n)$.
  + *(Sensitivity conjecture)* For every Boolean function $f : {-1, 1}^n -> {-1, 1}$, $s(f) >= sqrt(deg(f))$.
] <p16-cq-thm-huang>

#proof[
  *(Part 1).* Construct inductively a $2^n times 2^n$ symmetric signed adjacency matrix $A_n$ of $Q_n$ (entries $plus.minus 1$ on edges of $Q_n$, $0$ elsewhere) via $A_1 = mat(0, 1; 1, 0)$ and
  $
    A_n := mat(A_(n - 1), I_(2^(n - 1)); I_(2^(n - 1)), -A_(n - 1)).
  $
  By induction, $A_n^2 = n I_(2^n)$ (the off-diagonal blocks $A_(n - 1) - A_(n - 1)$ cancel!), so every eigenvalue of $A_n$ is $plus.minus sqrt(n)$. Since $"tr"(A_n) = 0$, $A_n$ has $2^(n - 1)$ eigenvalues equal to $+sqrt(n)$ and $2^(n - 1)$ equal to $-sqrt(n)$. Let $A_H$ be the principal submatrix of $A_n$ indexed by the $m = 2^(n - 1) + 1$ vertices of $H$. By Cauchy's interlacing theorem (Part IV, Chapter 5), the largest eigenvalue $lambda_1(A_H)$ is at least the $(2^n - m + 1)$-th $= 2^(n - 1)$-th largest eigenvalue of $A_n$, which is $+sqrt(n)$! Taking a unit eigenvector $v$ of $A_H$ with $A_H v = lambda_1 v$ and letting $u$ achieve $|v_u| = max_w |v_w| > 0$,
  $
    sqrt(n) |v_u| <= |lambda_1 v_u| = |sum_(w tilde_H u) (A_H)_(u, w) v_w| <= deg_H(u) dot.c |v_u| => Delta(H) >= deg_H(u) >= sqrt(n).
  $

  *(Part 2).* Let $d = deg(f)$. The case $d = 0$ is immediate. Choose $S$ of size $d$ with $hat(f)(S) != 0$ and fix all coordinates outside $S$. Since no nonzero Fourier coefficient strictly contains $S$, this restriction retains that nonzero top coefficient and cannot increase sensitivity. Relabel the coordinates so $d = n$ and $hat(f)([n]) != 0$. Define $g(x) := f(x) dot.c chi_([n])(x)$ and $U := { x in {-1, 1}^n | g(x) = 1 }$. Since $hat(f)([n]) = EE[g] != 0$, either $|U| > 2^(n - 1)$ or $|overline(U)| > 2^(n - 1)$; without loss of generality $|U| >= 2^(n - 1) + 1$. For any edge $(x, y)$ of $Q_n$, $chi_([n])(x) = -chi_([n])(y)$, so $x, y in U$ implies $f(x) = -f(y)$! Thus every neighbor of $x$ inside the induced subgraph $Q_n[U]$ is a sensitive coordinate of $f$ at $x$, giving $s(f) >= Delta(Q_n[U]) >= sqrt(n) = sqrt(deg(f))$.
]

#reference-note[
  Communication complexity, fooling sets, rank, and discrepancy follow Rao--Yehudayoff, *Communication Complexity and Applications* [17, Chapters 1--4]; query complexity and Huang's proof follow Huang (2019, *Annals of Mathematics*).
]

== Exercises <p16-cq-sec-exercises>

#exercise("Streaming space lower bound from communication complexity")[
  Reduce Set Disjointness $"DISJ"_n$ to exact computation of $F_infinity := max_i f_i$ in a one-pass insertion stream: Alice inserts each member of her set once and passes the memory state to Bob, who does the same for his set. Show that $F_infinity = 2$ if and only if the sets intersect, and deduce an $Omega(n)$ deterministic space lower bound.
] <p16-cq-exer-stream-comm>

#exercise("Tightness of Huang's quadratic bound")[
  For $n = m^2$, consider the Boolean function $f(x) = or.big_(i=1)^m and.big_(j=1)^m x_(i, j)$ (the $m times m$ Tribes/OR-of-ANDs function). Compute its sensitivity $s(f)$ and its degree $deg(f)$ (or decision-tree depth $D(f)$), verifying $s(f) = sqrt(n)$ while $D(f) = n$.
] <p16-cq-exer-tribes-sens>

#import "/notes/common/template.typ": solution

== Finite Automata and Formal Languages

#solution(<tcs-u1-exer-mod5>)[
  Take $Q = {0, 1, 2, 3, 4}$, $Sigma = {0, 1}$, $q_0 = 0$, $F = {0}$, and $delta(r, b) := (2 r + b) mod 5$. Let $"val"(w)$ be the integer represented by $w$ in binary (with $"val"(epsilon) = 0$). For $w = epsilon$, $hat(delta)(0, epsilon) = 0 = "val"(epsilon) mod 5$. Assuming $hat(delta)(0, w) equiv "val"(w) mod 5$, for any $b in {0, 1}$ we have $"val"(w b) = 2 "val"(w) + b$, hence
  $
    hat(delta)(0, w b) = delta(hat(delta)(0, w), b) equiv 2 "val"(w) + b = "val"(w b) mod 5.
  $
  Thus $hat(delta)(0, w) = 0$ if and only if $5 divides "val"(w)$.
]

#solution(<tcs-u1-exer-kth-from-end>)[
  Consider the $2^k$ strings $Sigma^k = {0, 1}^k$. Let $u, v in {0, 1}^k$ be distinct, and let $j in {1, dots, k}$ be a position where $u_j != v_j$. Append $z := 0^(j - 1)$. In both $u z$ and $v z$ (which have length $k + j - 1$), the $k$-th symbol from the end is at index $(k + j - 1) - k + 1 = j$, which is $u_j$ in $u z$ and $v_j$ in $v z$. Since $u_j != v_j$, exactly one of $u z, v z$ lies in $L_k$. Hence all $2^k$ strings in ${0, 1}^k$ lie in distinct $tilde.op_(L_k)$ equivalence classes, and @tcs-u1-thm-myhill-nerode implies every DFA for $L_k$ has at least $2^k$ states.
]

#solution(<tcs-u1-exer-cfl-reg>)[
  Given a PDA $P = (Q_P, Sigma, Gamma, delta_P, q_P, F_P)$ recognizing $L$ and a DFA $D = (Q_D, Sigma, delta_D, q_D, F_D)$ recognizing $R$, define the product PDA with state set $Q_P times Q_D$, start state $(q_P, q_D)$, accepting set $F_P times F_D$, and stack alphabet $Gamma$. On an $epsilon$-transition of $P$ from $p$ to $p'$, the product transitions from $(p, q)$ to $(p', q)$ with the same stack action; on an input symbol $a in Sigma$, it transitions from $(p, q)$ to $(p', delta_D(q, a))$ whenever $P$ transitions from $p$ to $p'$ on $a$. A computation accepts $w$ precisely when $P$ accepts $w$ and $D$ ends in $F_D$, so the product PDA recognizes $L inter R$.

  If $L_0 = { w in {a, b, c}^* | hash_a(w) = hash_b(w) = hash_c(w) }$ were context-free, then $L_0 inter a^* b^* c^* = { a^n b^n c^n | n in NN }$ would also be context-free, contradicting @tcs-u1-thm-cfg-pumping.
]

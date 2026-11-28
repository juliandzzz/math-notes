#import "/notes/common/template.typ": solution

== Foundations of Modern Cryptography

#solution(<tcs-u8-exer-negl>)[
  Fix any $c > 0$. Choose $n_1, n_2$ so $mu_1(n) < (1 / 2) n^(-c)$ for $n >= n_1$ and $mu_2(n) < (1 / 2) n^(-c)$ for $n >= n_2$; then $(mu_1 + mu_2)(n) < n^(-c)$ for $n >= max(n_1, n_2)$. For $p(n) <= A n^d$ (large $n$), pick $n_0$ so $mu_1(n) < (1 / A) n^(-(c + d))$ for $n >= n_0$; then $p(n) mu_1(n) < n^(-c)$. An example decaying slower than $2^(-n)$ yet negligible is $mu(n) = 2^(-sqrt(n))$ (or $n^(-log_2 n)$): for any $c > 0$, $n^c 2^(-sqrt(n)) = 2^(c log_2 n - sqrt(n)) -> 0$.
]

#solution(<tcs-u8-exer-det-cpa>)[
  The IND-CPA adversary picks any two distinct equal-length messages $m_0 != m_1$, queries its encryption oracle on $m_0$ to receive $c_0 = "Enc"_k(m_0)$, then submits $(m_0, m_1)$ as its challenge pair and receives $c^* = "Enc"_k(m_b)$. Because $"Enc"_k$ is deterministic and decryptable (hence injective on messages for fixed $k$), $c^* = c_0$ iff $b = 0$. The adversary outputs $0$ if $c^* = c_0$ and $1$ otherwise, winning with probability $1$ (advantage $1 / 2$, non-negligible).
]

#solution(<tcs-u8-exer-shannon-otp>)[
  Fix a uniform distribution over $cal(M)$ and any ciphertext $c$ occurring with nonzero probability. Let $cal(M)_c := { "Dec"_k(c) | k in cal(K) }$ be the set of all messages that can decrypt from $c$ under *some* key. Clearly $|cal(M)_c| <= |cal(K)|$. If $|cal(K)| < |cal(M)|$, there exists $m^* in cal(M) without cal(M)_c$, for which $"Pr"[M = m^* | C = c] = 0 != 1 / |cal(M)| = "Pr"[M = m^*]$, contradicting perfect secrecy.
]

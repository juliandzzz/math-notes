#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 4 --- Fields: Extensions and Galois Theory])

#solution(<ext3B-exer-cube-root-splitting>)[
  *(a) Degree and basis.* Continuing @co3-exer-cube-root, $x^3 - 2$ is monic, irreducible over
  $QQ$, and vanishes at $alpha = root(3, 2)$, so it is the minimal polynomial $m_alpha$ of $alpha$
  over $QQ$. By @co3-thm-simple-extension, $[QQ(alpha) : QQ] = "deg" m_alpha = 3$ and
  $QQ(alpha) tilde.equiv QQ[x] slash (x^3 - 2)$ with $QQ$-basis $(1, alpha, alpha^2)$.

  *(b) Splitting field and tower law.* Over $CC$,
  $x^3 - 2 = (x - alpha)(x - alpha omega)(x - alpha omega^2)$, where
  $omega = e^(2 pi i slash 3) = (-1 + i sqrt(3)) slash 2$ satisfies $omega^2 + omega + 1 = 0$. The
  field generated over $QQ$ by all three roots is $L = QQ(alpha, alpha omega, alpha omega^2)$,
  which equals $QQ(alpha, omega)$ because $omega = (alpha omega) slash alpha$ and
  $alpha omega^2 = (alpha omega)^2 slash alpha$. Thus $L$ is a splitting field of $x^3 - 2$ over
  $QQ$ (@ext3B-def-splitting). Since $omega$ is a root of $x^2 + x + 1 in QQ(alpha)[x]$ while
  $QQ(alpha) subset.eq RR$ and $omega in.not RR$ (the quadratic has negative discriminant $-3$),
  $x^2 + x + 1$ has no root in $QQ(alpha)$ and is therefore irreducible over $QQ(alpha)$. By
  @co3-thm-simple-extension applied over $QQ(alpha)$, $[L : QQ(alpha)] = 2$, and @co3-thm-tower-law
  yields $[L : QQ] = [L : QQ(alpha)] dot [QQ(alpha) : QQ] = 2 dot 3 = 6$ (matching
  @ext3B-ex-splitting-cubic). This gives a concrete splitting field whose degree strictly exceeds
  the degree of the defining cubic.

  *(c) Non-Galois subfield and fixed-field subgroup.* Because $x^3 - 2$ is separable over $QQ$, its
  splitting field $L slash QQ$ is Galois, so $|"Gal"(L slash QQ)| = [L : QQ] = 6$ by
  @ext3B-thm-galois-order. Every $sigma in "Gal"(L slash QQ)$ permutes the three roots
  ${alpha, alpha omega, alpha omega^2}$ faithfully (since they generate $L$ over $QQ$), giving an
  injective homomorphism $"Gal"(L slash QQ) arrow.r.hook S_3$; matching orders forces
  $"Gal"(L slash QQ) tilde.equiv S_3$. Complex conjugation $tau(z) = overline(z)$ restricts to an
  automorphism of $L$ fixing $alpha in RR$ and interchanging $omega$ and $omega^2$, so
  $H = {id, tau}$ has order $2$ and $QQ(alpha) subset.eq L^H$. Since
  $[L : QQ(alpha)] = 2 = abs(H) = [L : L^H]$ (@ext3B-thm-artin-fixed-field), we obtain
  $QQ(alpha) = L^H$ and $"Gal"(L slash QQ(alpha)) = H$. Because a subgroup of order $2$ in $S_3$
  is not normal (@co3-ex-normal-vs-nonnormal), @ext3B-thm-ftgt implies that $QQ(alpha) slash QQ$
  is not Galois (indeed, every $QQ$-automorphism of $QQ(alpha) subset.eq RR$ must fix the unique
  real root $alpha$ of $x^3 - 2$, leaving only the identity).
]
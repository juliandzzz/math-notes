// Selected solutions for the Core exercises, in chapter order. The numbered
// "Selected Solutions" chapter that holds them is placed by `solutions()` in
// `content.typ`.
#import "/notes/common/template.typ": appendix-section, solution

#set text(size: 10.5pt)

#appendix-section([Chapter 11 --- Ideals and Dedekind Domains])

#solution(<ant3-exer-localization>)[
  In $R = ZZ[r]$ ($r = sqrt(-5)$), $O_K = R$ and $R tilde.equiv ZZ[x] slash (x^2 + 5)$.
  Modulo $2$, $R slash (2) tilde.equiv FF_2 [x] slash (x^2 + 1) = FF_2 [x] slash (x + 1)^2$, whose unique
  prime ideal corresponds to $p = (2, 1 + r)$ with $R slash p tilde.equiv FF_2$ and $N(p) = 2$. Modulo $3$,
  $R slash (3) tilde.equiv FF_3 [x] slash (x^2 - 1) = FF_3 [x] slash ((x - 1)(x + 1))$, giving two distinct
  prime ideals $q_1 = (3, 1 + r)$ ($r |-> -1 mod 3$) and $q_2 = (3, 1 - r)$ ($r |-> 1 mod 3$), each with
  quotient $FF_3$ and norm $3$.

  Expanding ideal products directly verifies both factorizations without invoking Chapter 13:
  $p^2 = (4, 2 + 2 r, -4 + 2 r) subset.eq (2)$, and conversely $2(1 + r) - (-4 + 2 r) = 6 in p^2$
  gives $6 - 4 = 2 in p^2$, so $p^2 = (2)$ (matching $N((2)) = 4 = N(p)^2$). Similarly,
  $q_1 q_2 = (9, 3(1 - r), 3(1 + r), 6) subset.eq (3)$, and $9 - 6 = 3 in q_1 q_2$ gives $q_1 q_2 = (3)$
  (matching $N((3)) = 9 = N(q_1) N(q_2)$).

  Localizing at $p$, note that $3 |-> 1 != 0$ in $R slash p tilde.equiv FF_2$, so $3 in R without p$ becomes
  a unit in $R_p$. Since $3 in q_1 inter q_2$, we obtain $q_1 R_p = q_2 R_p = R_p$. Meanwhile, in $R_p$,
  $6 = (1 + r)(1 - r)$ gives $2 = ((1 - r) slash 3)(1 + r) in (1 + r) R_p$, so $p R_p = (1 + r) R_p$ is
  principal and $(6) R_p = p^2 q_1 q_2 R_p = p^2 R_p = (1 + r)^2 R_p$. Finally, if $p = (a + b r)$ were
  principal in $R$, its norm would satisfy $a^2 + 5 b^2 = |N_(K slash QQ) (a + b r)| = N(p) = 2$, which
  has no integer solutions ($b != 0$ makes $a^2 + 5 b^2 >= 5$, while $b = 0$ makes it a square). Thus $p$
  is not principal in $R$.
]

#solution(<ant3-exer-inverses>)[
  Write $I=product_p p^(e_p)$, with only finitely many nonzero exponents,
  and choose $0!=a in I$. Factor the nonzero integral principal ideal as
  $ (a)=product_p p^(f_p). $
  Put $J=product_p p^(f_p-e_p)$. Since
  $(a) subset.eq I$, ideal containment (equivalently, comparison of the
  prime exponents after localization) gives $f_p>=e_p$ for every $p$.
  Hence $J$ is an integral ideal and $I J=(a)$.

  We show that the set $I^(-1)={x in K : x I subset.eq R}$ equals
  $a^(-1)J$. If $x in I^(-1)$ and $x!=0$, then $b=a x$ is a nonzero element
  of $R$, and $b I=a(x I) subset.eq (a)$. Factoring $(b)$ and comparing
  exponents gives $v_p ((b))+e_p>=f_p$, so $v_p ((b))>=f_p-e_p=v_p (J)$.
  Thus $(b) subset.eq J$, hence $b in J$ and $x=b/a in a^(-1)J$. The case
  $x=0$ is immediate. Conversely, if $x=b/a$ with $b in J$, then
  $ x I subset.eq a^(-1) J I = a^(-1) (a) = R, $
  so $x in I^(-1)$.

  Therefore $I^(-1)=a^(-1)J$ is a fractional ideal (multiplication by the
  nonzero denominator $a$ sends it into the integral ideal $J$), and
  $ I I^(-1)=a^(-1) I J=a^(-1)(a)=R. $
]
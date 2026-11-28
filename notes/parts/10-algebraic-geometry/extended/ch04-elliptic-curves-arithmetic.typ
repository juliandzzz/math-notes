#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Elliptic Curves, Modular Forms, and the Mordell--Weil Theorem <p10-note-elliptic-curves>

Part X brings together two branches of mathematics: algebraic number theory (#ref(<ant1-number-fields>)--@ant6-unit06) and algebraic geometry (#ref(<ag-unit-ideals>)--@ag-unit-projective). *Elliptic curves* are the simplest setting where both branches fuse into a single theory: they are smooth projective curves of genus $1$ with a marked rational point---making their points an *abelian group*---while over $CC$ they are complex tori (#note-ref(<p7-note-riemann-surfaces>, [Part VII Extended Note 5])), over $FF_p$ their point counts satisfy Hasse's Riemann-hypothesis bound, and over $QQ$ their rational points form a finitely generated abelian group (*Mordell--Weil*) governed by modular $L$-functions.

== Weierstrass Equations and the Group Law <p10-ec-sec-weierstrass>

#definition("Elliptic curve in short Weierstrass form")[
  Let $K$ be a field of characteristic $op("char")(K) != 2, 3$. A *(short) Weierstrass elliptic curve* over $K$ is the projective closure $E subset.eq PP^2$ of the smooth affine cubic
  $
    E : y^2 = x^3 + A x + B quad (A, B in K),
  $
  with homogeneous equation $Y^2 Z = X^3 + A X Z^2 + B Z^3$ and distinguished point at infinity $cal(O) = [0 : 1 : 0]$. Smoothness is equivalent to non-vanishing of the *discriminant*
  $
    Delta_E := -16 (4 A^3 + 27 B^2) != 0,
  $
  and the isomorphism class of $E$ over $overline(K)$ is uniquely determined by its *$j$-invariant*
  $
    j(E) := -1728 dot (4 A)^3 / Delta_E = 1728 dot (4 A^3) / (4 A^3 + 27 B^2).
  $
] <p10-ec-def-weierstrass>

#proposition([Chord-and-tangent group law on $E(K)$])[
  On the set of $K$-rational points $E(K) = {(x, y) in K^2 : y^2 = x^3 + A x + B} union {cal(O)}$, define the binary operation $+$ with identity $cal(O)$ by requiring that three collinear points $P, Q, R$ (counted with intersection multiplicity along a projective line $L subset.eq PP^2$) satisfy $P + Q + R = cal(O)$. Explicitly:
  + *Negation:* $-(x, y) = (x, -y)$ and $-cal(O) = cal(O)$.
  + *Addition of $P = (x_1, y_1)$ and $Q = (x_2, y_2)$ with $P != -Q$:* set the slope
    $
      lambda := cases((y_2 - y_1) / (x_2 - x_1) & "if" x_1 != x_2, (3 x_1^2 + A) / (2 y_1) & "if" P = Q "and" y_1 != 0),
    $
    and let $x_3 = lambda^2 - x_1 - x_2$, $y_3 = lambda (x_1 - x_3) - y_1$. Then $P + Q = (x_3, y_3)$.
  Then $(E(K), +, cal(O))$ is an *abelian group*, isomorphic to the degree-$0$ Picard group $op("Pic")^0 (E)$ via $P |-> [(P) - (cal(O))]$.
] <p10-ec-prop-group-law>

#proof[
  A line $y = lambda x + nu$ meets $E$ at the roots of $x^3 - lambda^2 x^2 + (A - 2 lambda nu) x + (B - nu^2) = 0$. By Vieta's formula, the sum of the three $x$-coordinates is $x_1 + x_2 + x_3 = lambda^2$, giving $x_3 = lambda^2 - x_1 - x_2$, and reflecting the third intersection point $(x_3, lambda x_3 + nu)$ across the $x$-axis gives $y_3 = -(lambda x_3 + nu) = lambda (x_1 - x_3) - y_1$. Commutativity, identity $cal(O)$, and inverses are immediate from symmetry.
  Associativity follows conceptually from Riemann--Roch (#note-ref(<p7-note-riemann-surfaces>, [Part VII Extended Note 5])): for any $P, Q in E$, the map $Phi : E -> op("Pic")^0 (E)$, $P |-> [(P) - (cal(O))]$, is a bijection (for every degree-$0$ divisor $D$, $ell(D + (cal(O))) = 1$ since $g(E) = 1$, giving a unique effective point $P$ linearly equivalent to $D + (cal(O))$). If a line $L$ cuts $E$ in $P + Q + R$ while $Z = 0$ cuts $E$ in $3 (cal(O))$, then $op("div")(L slash Z) = (P) + (Q) + (R) - 3 (cal(O))$, so $Phi(P) + Phi(Q) + Phi(R) = 0$ in the abelian group $op("Pic")^0 (E)$. Hence $+$ is transported from the group operation of $op("Pic")^0 (E)$ and is automatically associative.
] <p10-ec-proof-group-law>

== Complex Uniformization, Weierstrass $pee$, and Modular Forms <p10-ec-sec-modular>

Over $CC$, every elliptic curve is a complex torus $CC slash Lambda$, turning the algebraic group law of @p10-ec-prop-group-law into ordinary addition of complex numbers modulo a lattice.

#definition([Weierstrass $pee$-function and Eisenstein series])[
  Let $Lambda = ZZ omega_1 + ZZ omega_2 subset.eq CC$ be a rank-$2$ lattice. The *Weierstrass $pee$-function* is the doubly periodic meromorphic function
  $
    pee(z; Lambda) := 1 / z^2 + sum_(omega in Lambda without {0}) (1 / (z - omega)^2 - 1 / omega^2),
  $
  and for even $k >= 4$ the *Eisenstein series* of weight $k$ is $G_k (Lambda) := sum_(omega in Lambda without {0}) omega^(-k)$.
] <p10-ec-def-weierstrass-p>

#theorem("Complex uniformization of elliptic curves")[
  Set $g_2 (Lambda) := 60 G_4 (Lambda)$ and $g_3 (Lambda) := 140 G_6 (Lambda)$. Then $pee$ satisfies the algebraic differential equation
  $
    pee'(z)^2 = 4 pee(z)^3 - g_2 (Lambda) pee(z) - g_3 (Lambda),
  $
  the discriminant $Delta(Lambda) := g_2 (Lambda)^3 - 27 g_3 (Lambda)^2$ is nonzero. For the projective cubic
  $E_Lambda : Y^2 Z = 4 X^3 - g_2 (Lambda) X Z^2 - g_3 (Lambda) Z^3$, the map
  $
    Phi_Lambda : CC slash Lambda -> E_Lambda (CC), #h(1.5em) z |-> cases([pee(z) : pee'(z) : 1] & "if" z in.not Lambda, [0 : 1 : 0] & "if" z in Lambda)
  $
  is both a biholomorphism of Riemann surfaces and an isomorphism of abelian groups.
] <p10-ec-thm-uniformization>

#proof[
  Expanding $(z - omega)^(-2) - omega^(-2) = sum_(m >= 1) (m + 1) z^m omega^(-m - 2)$ near $z = 0$ (odd powers cancel by symmetry $omega <-> -omega$) yields $pee(z) = z^(-2) + 3 G_4 z^2 + 5 G_6 z^4 + O(z^6)$ and $pee'(z) = -2 z^(-3) + 6 G_4 z + 20 G_6 z^3 + O(z^5)$. Computing the Laurent expansion of $F(z) := pee'(z)^2 - (4 pee(z)^3 - 60 G_4 pee(z) - 140 G_6)$ shows that the $z^(-6), z^(-4), z^(-2), z^0$ terms all vanish. Thus $F$ is a doubly periodic *holomorphic* function on $CC$ vanishing at $0$, hence $F equiv 0$ by Liouville's theorem (#part-ref(<cha-c02>, [Part VII Chapter 2])).
  The three nonzero half-periods are zeros of the odd elliptic function $pee'$. Their $pee$-values are distinct: $pee$ has degree $2$ (its only pole on the torus is a double pole), so two distinct ramification points cannot have the same value. These three values are roots of $4 x^3 - g_2 x - g_3$, hence $Delta(Lambda) != 0$. The Laurent expansions give a holomorphic extension of $Phi_Lambda$ at $0$ using the coordinates $[pee slash pee' : 1 : 1 slash pee']$. The fibers of $pee$ are pairs $z,-z$ counted with multiplicity; where they are distinct, $pee'$ distinguishes them. Thus $Phi_Lambda$ is injective, and it is surjective by compactness and the open mapping theorem on the connected smooth cubic. A bijective holomorphic map of Riemann surfaces is a biholomorphism.

  To verify the group law, take the secant or tangent line through the images of $z_1,z_2$, and count its three intersection points with multiplicity. If the line is not the line at infinity, its pullback is the divisor $op("div")(a pee + b pee' + c) + 3 [0]$: the $3 [0]$ is the pullback of the line at infinity, which intersects $E_Lambda$ triply at $cal(O)$. For the line at infinity the pullback is $3 [0]$ itself. The sum of the points of a principal divisor of an elliptic function is zero modulo $Lambda$, by integrating $z f'(z) slash f(z)$ around a fundamental parallelogram. Hence the third intersection point corresponds to $-(z_1 + z_2)$, and the chord-and-tangent law agrees with addition on the torus.
] <p10-ec-proof-uniformization>

#definition([Modular forms for $op("SL")_2 (ZZ)$])[
  A *modular form of weight $k in ZZ$* for $op("SL")_2 (ZZ)$ is a holomorphic function $f : HH -> CC$ such that:
  + $f((a tau + b) slash (c tau + d)) = (c tau + d)^k f(tau)$ for all $mat(a, b; c, d) in op("SL")_2 (ZZ)$ and $tau in HH$;
  + $f$ is holomorphic at the cusp $i infinity$, meaning its Fourier expansion in $q := e^(2 pi i tau)$ has the form $f(tau) = sum_(n = 0)^infinity a_n q^n$.
  If $a_0 = 0$, $f$ is a *cusp form*. Writing $Lambda_tau = ZZ + ZZ tau$, $G_k (tau) := G_k (Lambda_tau)$ is a modular form of weight $k$ ($k >= 4$ even), while the *modular discriminant* $Delta(tau) = g_2 (tau)^3 - 27 g_3 (tau)^2 = (2 pi)^12 q product_(n >= 1) (1 - q^n)^24$ is the unique (up to scaling) cusp form of weight $12$ and never vanishes on $HH$.
] <p10-ec-def-modular-form>

== Reduction Modulo $p$, Hasse's Bound, and Torsion <p10-ec-sec-finite-fields>

For an elliptic curve $E$ defined over $QQ$ (cleared of denominators to $A, B in ZZ$), reducing the equation modulo any prime $p$ not dividing $Delta_E$ (*good reduction*) produces a smooth elliptic curve $tilde(E)_p$ over the finite field $FF_p$.

#theorem("Hasse's theorem on elliptic curves over finite fields")[
  Let $E$ be an elliptic curve over the finite field $FF_q$. Define the *trace of Frobenius* $a_q := q + 1 - |E(FF_q)|$. Then
  $
    |a_q| <= 2 sqrt(q).
  $
] <p10-ec-thm-hasse>

#proof-sketch[
  The $q$-power Frobenius endomorphism $phi_q : (x, y) |-> (x^q, y^q)$ of $E$ over $overline(FF)_q$ has degree $deg(phi_q) = q$, and its fixed points are precisely $E(FF_q) = ker(phi_q - 1)$. Since $phi_q - 1$ is separable, $|E(FF_q)| = deg(phi_q - 1)$. The degree function $deg : op("End")(E) -> ZZ_(>= 0)$ is a positive-definite quadratic form on the endomorphism ring, so
  $ deg(r phi_q - s dot 1) = r^2 q - r s a_q + s^2 >= 0 quad (r, s in ZZ), $
  where the mixed coefficient follows by substituting $r = s = 1$. Homogeneity extends nonnegativity to rational pairs and continuity to real pairs. Thus $a_q^2 - 4 q <= 0$, i.e. $|a_q| <= 2 sqrt(q)$.
] <p10-ec-proof-hasse>

#theorem("Nagell\u{2013}Lutz theorem on rational torsion")[
  Let $E : y^2 = x^3 + A x + B$ with $A, B in ZZ$ and $Delta = -16 (4 A^3 + 27 B^2) != 0$. If $P = (x, y) in E(QQ)$ is a nonzero torsion point of finite order, then:
  + $x, y in ZZ$;
  + Either $y = 0$ (so $2 P = cal(O)$) or $y^2$ divides $4 A^3 + 27 B^2$.
  In particular, the torsion subgroup $E(QQ)_"tors"$ is finite and effectively computable (and by Mazur's theorem, $E(QQ)_"tors"$ is isomorphic to $ZZ slash n ZZ$ for $1 <= n <= 10, 12$ or $ZZ slash 2 ZZ times ZZ slash 2 m ZZ$ for $1 <= m <= 4$).
] <p10-ec-thm-nagell-lutz>

== Heights, Infinite Descent, and the Mordell--Weil Theorem <p10-ec-sec-mordell-weil>

Even after computing torsion, $E(QQ)$ can have infinitely many rational points. The crowning structural theorem of rational arithmetic on elliptic curves states that $E(QQ)$ is nonetheless *finitely generated*.

#definition([Naive and canonical heights on $E(QQ)$])[
  For a rational number $x = m slash n$ in lowest terms ($gcd(m, n) = 1$, $n > 0$), its *multiplicative height* is $H(x) := max(|m|, n)$ and its *logarithmic height* is $h(x) := log H(x) >= 0$. For $P = (x, y) in E(QQ)$, set $h_x (P) := h(x)$ and $h_x (cal(O)) := 0$.
  The *N#("\u{00E9}")ron--Tate canonical height* is the limit $hat(h)(P) := lim_(n -> infinity) 4^(-n) h_x (2^n P)$.
] <p10-ec-def-height>

#theorem("Descent theorem and Mordell\u{2013}Weil theorem")[
  + *(Abstract Descent Lemma)* Let $A$ be an abelian group equipped with a height function $h : A -> RR_(>= 0)$ satisfying: (i) for every $B > 0$, ${P in A : h(P) <= B}$ is finite; (ii) for every $Q in A$ there exists $C_1 (Q)$ with $h(P + Q) <= 2 h(P) + C_1 (Q)$ for all $P in A$; (iii) there exists $C_2$ with $h(2 P) >= 4 h(P) - C_2$ for all $P in A$; and (iv) the index $[A : 2 A]$ is finite. Then $A$ is *finitely generated*.
  + *(Mordell--Weil theorem)* For every elliptic curve $E$ over a number field $K$, the group $E(K)$ is finitely generated:
    $
      E(K) tilde.eq E(K)_"tors" plus.o ZZ^(r_E),
    $
    where $r_E in NN$ is the *algebraic rank* of $E(K)$.
] <p10-ec-thm-mordell-weil>

#proof[
  We prove the Abstract Descent Lemma. For Mordell--Weil, apply it with the absolute logarithmic height of the $x$-coordinate (and height $0$ at $cal(O)$). The standard height estimates and Northcott's theorem give (i)--(iii). The *Weak Mordell--Weil Theorem* $|E(K) slash 2 E(K)| < infinity$ follows by Kummer theory using finiteness of the class group and finite generation of the relevant $S$-unit group, hence finiteness of that group modulo squares. For the underlying arithmetic finiteness theorems see @ant5-unit.
  Choose coset representatives $Q_1, dots, Q_m in A$ for $A slash 2 A$, and set $C_1 := max_i C_1 (-Q_i)$. Let $S := {P in A : h(P) <= (C_1 + C_2) slash 2 + 1}$, which is finite by (i), and let $G subset.eq A$ be the subgroup generated by $S union {Q_1, dots, Q_m}$. Suppose for contradiction that $A without G != emptyset$. By (i), $h$ achieves a minimum on $A without G$ at some point $P_0 in A without G$. Pick $Q_i$ such that $P_0 - Q_i = 2 P_1$ for some $P_1 in A$. Since $P_0 in.not G$ and $Q_i in G$, we must have $P_1 in.not G$, hence $h(P_1) >= h(P_0)$ by minimality. Combining (ii) and (iii) yields
  $
    4 h(P_0) <= 4 h(P_1) <= h(2 P_1) + C_2 = h(P_0 - Q_i) + C_2 <= 2 h(P_0) + C_1 + C_2,
  $
  which rearranges to $h(P_0) <= (C_1 + C_2) slash 2$, so $P_0 in S subset.eq G$, a contradiction. Therefore $G = A$ is finitely generated.
] <p10-ec-proof-mordell-weil>

#remark([Hasse--Weil $L$-function, Modularity, and Birch--Swinnerton-Dyer])[
  Assembling the local Frobenius traces $a_p = p + 1 - |tilde(E)_p (FF_p)|$ from @p10-ec-thm-hasse into an Euler product produces the *Hasse--Weil $L$-function*
  $
    L(E, s) := product_(p "good") (1 - a_p p^(-s) + p^(1 - 2 s))^(-1) product_(p "bad") L_p (E, s)^(-1) quad (op("Re")(s) > 3 slash 2).
  $
  The *Modularity Theorem* (Wiles, Taylor--Wiles, Breuil--Conrad--Diamond--Taylor) proves that for every elliptic curve $E slash QQ$, $L(E, s)$ equals the $L$-function of a normalized weight-$2$ cuspidal newform $f_E$ for $Gamma_0(N_E) subset.eq op("SL")_2(ZZ)$, where $N_E$ is the conductor. This yields analytic continuation and a functional equation on all of $CC$. The *Birch and Swinnerton-Dyer conjecture* predicts that the order of vanishing $op("ord")_(s = 1) L(E, s)$ equals the Mordell--Weil rank $r_E$---the elliptic-curve analogue of the analytic class number formula (@p10-ant-rem-class-number).
] <p10-ec-rem-bsd>

== Exercises <p10-ec-sec-exercises>

#exercise([Explicit group law on $y^2 = x^3 - 2$])[
  Verify that $P = (3, 5)$ lies on $E : y^2 = x^3 - 2$ over $QQ$. Compute $2 P$ using @p10-ec-prop-group-law, and deduce from @p10-ec-thm-nagell-lutz that $P$ has infinite order in $E(QQ)$ (so $r_E >= 1$).
] <p10-ec-ex-mordell-curve>

#exercise([Hasse bound on $y^2 = x^3 + x$ over $FF_p$])[
  For $E : y^2 = x^3 + x$ over $FF_p$ with $p equiv 3 (mod 4)$, use the map $(x, y) |-> (-x, y)$ and the fact that $-1$ is a non-square in $FF_p$ to prove directly that $|E(FF_p)| = p + 1$, hence $a_p = 0$.
] <p10-ec-ex-supersingular>

#exercise("Properties of the N\u{00E9}ron\u{2013}Tate canonical height")[
  Given that $|h_x (2 P) - 4 h_x (P)| <= C$ for all $P in E(QQ)$, prove that the limit $hat(h)(P) = lim_(n -> infinity) 4^(-n) h_x (2^n P)$ exists, satisfies $|hat(h)(P) - h_x (P)| <= C slash 3$ and $hat(h)(2 P) = 4 hat(h)(P)$, and vanishes iff $P in E(QQ)_"tors"$.
] <p10-ec-ex-canonical-height>

#exercise([Finiteness of $E(QQ)$ of bounded height])[
  Prove directly that for any $B > 0$ there are only finitely many rational numbers $x = m slash n$ with $h(x) <= B$, and hence only finitely many points $P in E(QQ)$ with $h_x (P) <= B$.
] <p10-ec-ex-northcott>

#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 3 --- Arithmetization, Representability, and Incompleteness])
#solution(<ch06-exer-q-model>)[
  Let the universe be $NN union {a}$, where $a$ is a new element. Let $"succ"$ be
  the usual successor on $NN$ and let $"succ"(a) = a$; let $0$ be the element $0$
  of the natural part. Then:

  - $"succ"$ is injective: on $NN$ it is the usual injection, $a$ is the only
    element mapped to $a$, and no natural number maps to $a$;
  - $0 != "succ"(x)$ for every $x$, since $a != 0$ and $0$ is not a successor of a
    natural number;
  - every nonzero element has a predecessor: $n + 1$ has predecessor $n$, and
    $a = "succ"(a)$.

  So the three successor axioms hold.

  Define addition so that it is the usual sum on $NN$, that $a + y = a$ for every
  $y$, and that $x + a = a$ for every $x$. These clauses are consistent, and at
  $(a, a)$ both give $a + a = a$. Then $x + 0 = x$ for every $x$. For
  $x + "succ"(y) = "succ"(x + y)$, check the cases. If $y in NN$ and $x in NN$,
  both sides are the ordinary $x + y + 1$. If $y in NN$ and $x = a$, then
  $a + "succ"(y) = a$ and $"succ"(a + y) = "succ"(a) = a$. If $y = a$ and $x in NN$,
  then $x + "succ"(a) = x + a = a$ and $"succ"(x + a) = "succ"(a) = a$. If
  $y = a$ and $x = a$, then $a + "succ"(a) = a$ and $"succ"(a + a) = "succ"(a) = a$.

  Define multiplication by $x dot 0 = 0$, $x dot y = a$ when $x = a$ and $y != 0$,
  $x dot a = a$ when $x in NN$, and the ordinary product on the natural part.
  Then $x dot 0 = 0$ by construction. For
  $x dot "succ"(y) = x dot y + x$: on the natural part this is the ordinary
  recursion; if $x = a$ and $y in NN$ then both sides are $a$; if $x = a$ and
  $y = a$ then both sides are $a$; and if $x in NN$ and $y = a$, then
  $x dot "succ"(a) = x dot a = a$ while $x dot a + x = a + x = a$.

  Interpret $<=$ by the formula $exists z, (z + x = y)$, as Q permits.

  In this model $"succ"(a) = a$, so $forall x, ("succ"(x) != x)$ is false, while
  Q is true in the structure. Unavoidably the model is infinite: on a finite set
  an injective map into itself is surjective, so it cannot miss the value $0$;
  more directly, axioms 1--3 say that $"succ"$ is injective with $0$ outside its
  image, which no finite set admits. The identity $0 + x = x$ does hold in this
  model; the separate construction of @ch06-ex-q-model witnesses its failure.
]

#solution(<ch06-exer-con-implies-g>)[
  Let $G$ be the G#("\u{00F6}")del sentence, so $T tack.r G <-> not "Prov"_T (overline(G))$, and
  write $C$ for $"Prov"_T (overline(G))$ to keep the formulas readable. We prove
  $T tack.r "Con"_T -> G$, that is $T tack.r not "Prov"_T (overline(bot)) -> not C$,
  using conditions 1--3 of @ch06-def-hbl.

  From $T tack.r G -> not C$, condition 1 gives
  $ T tack.r "Prov"_T (overline(G -> not C)). $
  Condition 2 applied to that implication then gives
  $ T tack.r C -> "Prov"_T (overline(not C)). quad (1) $

  The propositional tautology $not C -> (C -> bot)$ is provable in $T$, so
  conditions 1 and 2 give
  $
    T tack.r "Prov"_T (overline(not C)) \
    &-> "Prov"_T (overline(C -> bot)). quad (2)
  $

  Condition 2 applied to $overline(C -> bot)$ gives
  $
    T tack.r "Prov"_T (overline(C -> bot)) \
    &-> ("Prov"_T (overline(C)) -> "Prov"_T (overline(bot))). quad (3)
  $

  Condition 3 applied to $G$ gives
  $
    T tack.r "Prov"_T (overline(G)) -> "Prov"_T (overline("Prov"_T (overline(G)))),
  $
  that is, since $C$ abbreviates $"Prov"_T (overline(G))$,
  $ T tack.r C -> "Prov"_T (overline(C)). quad (4) $

  Chaining (1), (2), and (3) yields
  $
    T tack.r C \
    &-> ("Prov"_T (overline(C)) -> "Prov"_T (overline(bot))),
  $
  combining this
  with (4) gives
  $ T tack.r C -> "Prov"_T (overline(bot)). $
  By contraposition
  $ T tack.r not "Prov"_T (overline(bot)) -> not C, $
  which is $T tack.r "Con"_T -> G$ because $not C$ is equivalent to $G$.

  Proving the conditional $T tack.r "Con"_T -> G$ does not establish its
  antecedent $"Con"_T$. Assuming $T$ is consistent, however, rules out
  $T tack.r "Con"_T$: detaching $G$ would give $T tack.r C$ by condition 1 and
  $T tack.r not C$ from $T tack.r G <-> not C$, contradicting consistency.
  Together, consistency of $T$ and the formalized implication yield
  $T tack.r.not "Con"_T$ (@ch06-thm-godel2).
]

#solution(<ch06-exer-omega-fallacy>)[
  The argument has a correct first half and a false inference.

  The correct first half is that, for each fixed numeral $overline(n)$, the theory $T$
  proves $not "Prf"^*_T (overline(n), overline(bot))$. Since $T$ is consistent, no numeral
  codes a proof of $bot$, so the numeral instance $"Prf"^*_T (overline(n), overline(bot))$
  is false. By @ch06-thm-computable-representable, Q proves its negation, and so
  does $T$.
  This is a theorem *schema*: the
  metatheory proves a statement for each $n$, and the proofs are obtained one at a
  time, from the computation that $n$ fails to be a proof.

  The false step is the passage from that schema to the single sentence
  $forall x, not "Prf"^*_T (x, overline(bot))$, and then to $"Con"_T$ (which is the same
  sentence, since $"Con"_T$ is $not exists x, "Prf"^*_T (x, overline(bot))$). Having a
  proof of $A(overline(n))$ for every $n$ does not produce a proof of
  $forall x, A(x)$: that inference is the *$omega$-rule*, and it is not a rule of
  first-order logic. Formalizing it would require a single finite derivation; the
  schema supplies none. The metalinguistic "every numeral fails to be a proof,
  therefore no number is a proof" is valid in the standard model $NN$, but
  provability in $T$ is not truth in $NN$.

  Whereas $omega$-inconsistency means proving $exists x, A(x)$ alongside every
  $not A(overline(n))$, the student's inference requires *$omega$-completeness*: closure
  under the infinitary $omega$-rule passing from $T tack.r A(overline(n))$ for all $n$ to
  $T tack.r forall x, A(x)$. The complete theory $"Th"(NN)$ is $omega$-complete,
  whereas consistent computably axiomatized theories extending Q are not.
  Specifically, whenever $T$ is a consistent, computably axiomatized theory
  for which the certified provability predicate
  $"Prov"_T (y) := exists p, "Prf"^*_T (p, y)$ satisfies the
  Hilbert--Bernays--L#("\u{00F6}")b derivability conditions 1--3 of #ref(<ch06-def-hbl>)---in
  particular, whenever $T$ interprets PRA, as $T = "PA"$ does---@ch06-thm-godel2
  shows $T tack.r.not "Con"_T$, so $T$ cannot derive this instance of the
  $omega$-rule. Indeed, even for an arbitrary consistent, computably axiomatized
  extension $T$ of Q, full $omega$-completeness already fails by
  @ch06-thm-godel1: letting $G$ satisfy
  $T tack.r G <-> forall p, not "Prf"^*_T (p, overline(G))$, consistency gives
  $T tack.r.not G$, so representability yields
  $T tack.r not "Prf"^*_T (overline(n), overline(G))$ for every $n$ without $T$
  proving $forall p, not "Prf"^*_T (p, overline(G))$.
]

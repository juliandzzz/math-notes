#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Note 3 --- Advanced Model Theory and Expressive Power])
#solution(<ch01-exer-categoricity>)[
  Let $A$ be the second-order sentence of the exercise and let
  $M = (|M|, 0^M, s^M, +^M, dot^M)$ be a full model of $A$. By MLC Proposition 15.2.4,
  every full model of $A$ is isomorphic to $NN$. The argument below uses the
  two successor axioms, the recursion equations for $+$ and $dot$, and the
  second-order induction axiom
  $ forall X, ((X(0) and forall x, (X(x) -> X(s(x)))) -> forall x, X(x)) . $

  *(a) Every element is a numeral.* Let $X = {(s^M)^n (0^M) : n in NN}$ be the set of
  denotations of numerals in $M$. It contains $0^M = (s^M)^0 (0^M)$, and it is closed
  under $s^M$, since $s^M ((s^M)^n (0^M)) = (s^M)^(n+1) (0^M)$ is again a numeral. Because
  $M$ is a *full* model, every subset of $|M|$ is in the range of the relation variable
  $X$ of the induction axiom, and in particular this $X$ is. The induction axiom therefore
  gives $X = |M|$: every element of the universe is $(s^M)^n (0^M)$ for some $n in NN$.

  *(b) The numeral map is an isomorphism.* Define $i : NN -> |M|$ by
  $i(n) = (s^M)^n (0^M)$. Part (a) says that $i$ is surjective. It is injective: suppose
  $i(m) = i(n)$ with $m < n$, so $(s^M)^n (0^M) = (s^M)^m (0^M)$. If $m >= 1$, both sides
  are values of $s^M$, and applying injectivity of $s^M$ --- the first axiom of $A$ --- exactly
  $m$ times gives $(s^M)^(n-m) (0^M) = 0^M$ with $n - m >= 1$. If $m = 0$ the same equation
  $(s^M)^n (0^M) = 0^M$ holds directly. Either way $0^M$ is a value of $s^M$, which the
  axiom that $0$ is not a successor forbids. So $i$ is a bijection.

  It preserves $0$ by definition, and $i(n+1) = s^M (i(n))$ by definition of $i$, so it
  preserves $s$. The recursive equations for $+$ and $dot$ then force preservation. For
  $+$ one fixes $n$ and inducts on $m$: $i(n+0)=i(n)=i(n)+^M 0^M$,
  and
   $
     i(n + (m+1))
      &= i((n+m)+1) \
      &= s^M (i(n+m)) \
      &= s^M (i(n) +^M i(m)) \
     &= i(n) +^M i(m+1),
   $
  where the middle equality is the induction hypothesis and the last is the recursion
  clause for $+^M$ in $M$. For $dot$, the induction uses the multiplication
  recursion and the fact just proved that $i$ preserves addition.
  Hence $i$ is an isomorphism, and $A$ is categorical.

  *(c) The step with no first-order counterpart.* The step is in (a): the appeal to the
  induction axiom with the relation variable $X$ ranging over *all* subsets of $|M|$, in
  particular over the set of numerals. A first-order induction schema refers
  only to subsets definable by formulas with parameters. In a nonstandard
  model the numeral set is not such a subset: it is proper and closed under
  successor, so definability would contradict an instance of induction. This
  is the gap that compactness exploits.
  compactness exploits.

  _Isomorphism versus elementary equivalence._ By @ch01-thm-no-categoricity, no
  satisfiable first-order theory $T$ has all its models isomorphic to $NN$: isomorphism
  invariance would force $NN models T$, after which adjoining a new constant $c$ with
  $s^n (0) < c$ for all $n$ to $T union "Th"(NN)$ is finitely satisfiable in $NN$ and
  hence, by compactness, yields a nonstandard model elementarily equivalent to $NN$ but
  not isomorphic to it (MLC Theorem 5.5.8; distinct from MLC Theorem 5.5.6 on
  non-definability of well-foundedness). Thus $"Th"(NN)$ characterizes $NN$ up to
  *elementary equivalence* (which isomorphism implies by MLC Theorem 5.5.1), whereas
  only full second-order logic characterizes $NN$ up to *isomorphism*.
]



#solution(<ch02-exer-kripke>)[
  _Part (a)._ Let $K = {alpha, beta, gamma}$ with $beta <= alpha$, $gamma <= alpha$,
  the reflexive instances, and no other comparabilities, so $beta$ and $gamma$ are
  incomparable refinements of $alpha$. Set
  $v_beta (P) = top$, $v_beta (Q) = bot$, $v_gamma (P) = bot$, $v_gamma (Q) = top$, and
  $v_alpha (P) = v_alpha (Q) = bot$. Monotonicity holds: the only strict instances of
  $<=$ are $beta <= alpha$ and $gamma <= alpha$, and $alpha$ evaluates both variables to
  $bot$, so no true value has to be propagated.

  At $alpha$ the nodes below it are $alpha$, $beta$ and $gamma$. Since $beta forces P$
  and $beta$ does not force $Q$, the clause for $->$ fails at $beta$ and
  $alpha$ does not force $P -> Q$. Since $gamma$ forces $Q$ and does not force $P$, the
  same clause fails at $gamma$ and $alpha$ does not force $Q -> P$. Hence $alpha$ forces
  neither disjunct, so it does not force $(P -> Q) or (Q -> P)$, which is therefore not
  Kripke-valid and so not intuitionistically valid. The formula is classically valid: in
  a two-valued valuation, if $Q$ is true then $P -> Q$, and if $Q$ is false then
  $Q -> P$ holds vacuously.

  _Part (b)._ Let $alpha$ be a node of an arbitrary Kripke model; we show that $alpha$
  forces $not not (P or not P)$, that is, that no $beta <= alpha$ forces
  $not (P or not P)$. Suppose $beta <= alpha$ and $beta$ forces $not (P or not P)$,
  which by the clause for $not$ means that no $delta <= beta$ forces $P or not P$.

  First, no $delta <= beta$ forces $P$: if $delta <= beta$ and $delta$ forces $P$, then
  $delta$ forces $P or not P$ because $delta <= delta$, contradiction. Hence $beta$
  forces $not P$, again by the clause for $not$. But then $beta$ forces $P or not P$, its
  second disjunct holding at $beta$ itself, and that contradicts the previous paragraph.
  So no such $beta$ exists, and every node of every Kripke model forces
  $not not (P or not P)$.

  The two parts together show that double negation behaves unevenly. It cannot be
  removed from an atom: the two-node model of @ch02-prop-lem-fails has a node forcing
  $not not P$ but not $P$, so $not not P -> P$ is not intuitionistically valid. But it
  still permits the theorem $not not (P or not P)$, which is weaker than
  $P or not P$ in intuitionistic logic.
]

#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 5 --- Lambda Calculus and Type Theory])
#solution(<ch07-exer-subst>)[
  Throughout, $z$ denotes a variable chosen fresh, that is, outside
  $"fv"(t) union "fv"(s) union {x}$, and a substitution $(lambda y. t) [s / x]$
  stops at the binder when $y = x$ and renames $y$ when $y != x$ and
  $y in "fv"(s)$.

  (a) $(lambda y. x y) [y / x]$. Because $y != x$ and $y in "fv"(y)$, rename
  the binder to a fresh variable $z$ before substituting:
  $
    (lambda y. x y) [y / x] = lambda z. (x z) [y / x] = lambda z. y z.
  $
  Naive substitution would give $lambda y. y y$, the self-application
  function, whereas $lambda z. y z$ applies the free variable $y$ to its
  argument. Thus the side condition is essential.

  (b) $(lambda x. lambda y. x y) [y / x]$. The only occurrence of $x$ is bound
  by the outer abstraction, so substitution stops at $lambda x$ and leaves the
  term unchanged: $(lambda x. lambda y. x y) [y / x] = lambda x. lambda y. x y$.
  Nothing is inserted under $lambda y$, so naive substitution gives the same
  term.

  (c) $(lambda y. lambda x. y x) [x / y]$. The outer binder $lambda y$ binds
  $y$, so $y$ has no free occurrence in the term. Substitution stops at the
  outer binder and leaves the term unchanged: $lambda y. lambda x. y x$. Naive
  substitution gives the same term.

  (d) $(lambda x. lambda x. x) [y / x]$. The inner binder shadows the outer
  one, so $x$ has no free occurrence in the term. Substitution leaves
  $lambda x. lambda x. x$ unchanged (behaving identically to the
  $alpha$-equivalent representative $lambda x. lambda w. w$). Naive
  substitution gives the same term.

  (e) $(lambda x. lambda y. x) [y / x]$. Again $x$ is bound by the outer
  abstraction, so substitution stops at $lambda x$ and yields
  $lambda x. lambda y. x$. Naive substitution gives the same term.

  (f) $(x (lambda x. x)) [lambda z. z / x]$. The first occurrence of $x$ is
  free, while the second is bound by $lambda x$:
  $
    (x (lambda x. x)) [lambda z. z / x] = (lambda z. z) (lambda x. x).
  $
  Because the substituted term $lambda z. z$ is closed (and the inner
  binder shadows $x$), no renaming occurs and naive substitution gives the
  same term.
]

#solution(<ch07-exer-typing>)[
  (a) Write $Gamma_1 := f : A -> A, x : A$. Two applications of (var) give
  $Gamma_1 tack.r f : A -> A$ and $Gamma_1 tack.r x : A$, so (imp elim) gives
  $Gamma_1 tack.r f x : A$. Applying (imp elim) again with
  $Gamma_1 tack.r f : A -> A$ gives $Gamma_1 tack.r f (f x) : A$. Two
  applications of (imp intro) discharge $x$ and then $f$, yielding
  $
    tack.r lambda f. lambda x. f (f x) : (A -> A) -> A -> A.
  $

  (b) In the context $Gamma_2 := f : A -> B, g : B -> C, x : A$, the (var)
  rule gives $f : A -> B$, $g : B -> C$, and $x : A$. One application of
  (imp elim) gives $Gamma_2 tack.r f x : B$, and a second combines it with
  $g : B -> C$ to give $Gamma_2 tack.r g (f x) : C$. Three applications of
  (imp intro) discharge $x$, then $g$, and then $f$, yielding
  $
    tack.r lambda f. lambda g. lambda x. g (f x)
      : (A -> B) -> (B -> C) -> A -> C.
  $
  Notice that the first abstracted argument receives $f$ and the second
  receives $g$, so the term computes the composition $g compose f$.

  (c) For arbitrary types $A$ and $B$, in the context $x : A, y : B$ the
  (var) rule gives $y : B$. One application of (imp intro) yields
  $x : A tack.r lambda y. y : B -> B$, and a second yields
  $
    tack.r lambda x. lambda y. y : A -> B -> B.
  $

  (d) Suppose $Gamma tack.r lambda x. x x : C$. By inversion on (imp intro),
  $C = A -> B$ for some types $A, B$ with $Gamma, x : A tack.r x x : B$. By
  inversion on (imp elim), there is a type $D$ such that
  $Gamma, x : A tack.r x : D -> B$ and $Gamma, x : A tack.r x : D$. The (var)
  rule forces $A = D -> B$ and $A = D$, hence $A = A -> B$, which is
  impossible for simple types by @ch07-prop-no-self-type. Thus the
  application rule (imp elim) fails: it requires a single type to equal a
  proper function type with itself as domain. In the untyped calculus this
  obstruction disappears because there are no type constraints on
  application: $x x$ is well-formed, and $omega$ fails even to terminate.
]

#solution(<ch07-exer-classical>)[
  (a) We prove $not not (P or not P)$, that is,
  $((P or not P) -> bot) -> bot$. Suppose $h : not (P or not P)$. Define
  $n_P := lambda p : P. h (op("inl") p) : not P$. Then
  $op("inr") n_P : P or not P$, and applying $h$ gives $h (op("inr") n_P) : bot$.
  Discharging $h$ proves $not not (P or not P)$.

  (b) Applying @ch07-thm-double-negation to $P or not P$ gives
  $
    (P or not P)^N
    &= not not (P^N or (P -> bot)^N) \
    &= not not (not not P or (not not P -> bot)).
  $
  Since $not not P -> bot$ is $not not not P$, intuitionistically equivalent
  to $not P$, the result is equivalent to $not not (not not P or not P)$.
  Apply part (a) to $not not P$ and use the same triple-negation equivalence
  on its second disjunct.

  (c) A negative formula $psi$ is built from $bot$ and negated atoms
  $not P$ using $and$, $->$, and $forall$. We show by induction on $psi$
  that $tack.r_i psi <-> psi^N$:
  - _Base cases._ $bot^N = bot$, so $bot <-> bot^N$ is immediate. For
    $psi = not P = P -> bot$, we have $psi^N = not not P -> bot = not not not P$,
    which is intuitionistically equivalent to $not P$.
  - _Conjunction._ $(psi_1 and psi_2)^N = psi_1^N and psi_2^N$, so the
    equivalence follows from the induction hypotheses for $psi_1$ and $psi_2$.
  - _Implication._ $(psi_1 -> psi_2)^N = psi_1^N -> psi_2^N$, and replacing
    domain and codomain using $psi_1 <-> psi_1^N$ and $psi_2 <-> psi_2^N$
    gives $(psi_1 -> psi_2) <-> (psi_1^N -> psi_2^N)$.
  - _Universal quantification._ $(forall x, psi)^N = forall x, psi^N$, which
    is equivalent to $forall x, psi$ by applying $psi <-> psi^N$ under the
    quantifier.
  Therefore, if $tack.r_c psi$ with $psi$ negative, @ch07-thm-double-negation
  gives $tack.r_i psi^N$, and combining with $tack.r_i psi^N -> psi$ yields
  $tack.r_i psi$: every classical derivation of a negative formula converts
  into a constructive proof.
]

#solution(<lam-exer-ch>)[
  Write $P^* = P$ for atoms and $(phi -> psi)^* = phi^* -> psi^*$; then a term
  of type $phi^*$ is a proof of $phi$.

  (a) For $phi = (P -> Q) -> (Q -> R) -> P -> R$ the translation is the type
  $(P -> Q) -> (Q -> R) -> P -> R$, inhabited by
  $
    lambda f. lambda g. lambda x. g (f x)
  $
  where $f : P -> Q$, $g : Q -> R$, and $x : P$ are the assumptions. The
  application $f x$ is (imp elim) deriving $Q$, the application $g (f x)$ is
  (imp elim) deriving $R$, and the three abstractions are three applications
  of (imp intro). Each application corresponds to modus ponens, each
  abstraction to implication introduction, and the bound variables to the
  discharged assumptions.

  (b) For $P and Q -> Q and P$ the translation uses a product type: a proof of
  a conjunction is a pair of proofs. The term is
  $
    lambda h. lr(chevron.l h.2, h.1 chevron.r)
  $
  where $h : P times Q$. Pairing is conjunction introduction and the
  projections $h.1$ and $h.2$ are conjunction elimination.

  (c) For distinct atomic types $P,Q$, suppose a closed inhabitant of
  $((P -> Q) -> P) -> P$ exists. Normalize it. Its head must be an abstraction
  $lambda h. t$ with $h : (P -> Q) -> P$ and $t : P$. In this context a normal
  $t$ of atomic type $P$ can only have the form $h u$ with $u : P -> Q$. The
  normal $u$ must be an abstraction $lambda p. v$, since no variable-headed
  term in the context of $h$ returns a value of type $P -> Q$. But in the
  resulting context $h : (P -> Q) -> P, p : P$, neither variable can head a
  term of type $Q$, and an abstraction cannot have atomic type. This rules
  out a normal inhabitant. By Curry--Howard there is no intuitionistic
  derivation of the Peirce schema. A classical proof uses
  double-negation elimination, which corresponds to a control operator rather
  than to a term of the pure calculus.
]

#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 7 --- Formal Syntax and Model Semantics])
#solution(<ch01-exer-size-depth>)[
  Write a term as $t = f (t_0, dots, t_(k-1))$ with $k >= 1$; nullary function symbols
  are the constants of @ch01-def-terms, so they are treated separately, and a term whose
  root is a function symbol of positive arity has at least one child.

 _Part (a)._ Put $d_i = "depth"(t_i)$ and $s_i = "size"(t_i)$. Then
  $
    "size"(t) &= 1 + sum_i s_i, \
    "depth"(t) + 1 &= 2 + max_i d_i, \
    "size"(t) - ("depth"(t) + 1) &= sum_i s_i - 1 - max_i d_i.
  $
  By @ch01-prop-size-depth, $s_i >= d_i + 1$ for every $i$, so the right-hand side is at least
  $
    sum_i (d_i + 1) - 1 - max_i d_i = k - 1 + (sum_i d_i - max_i d_i),
  $
  and this is at least $k - 1$ because a sum dominates its largest term. If $k >= 2$ the difference
  is therefore at least $1$, and the inequality is strict.

  Equality therefore forces $k = 1$, giving $t = f (t_0)$ with difference
  $s_0 - 1 - d_0$, which vanishes if and only if $s_0 = d_0 + 1$. By structural induction, equality
  holds for every variable and constant (size $1$, depth $0$, no symbol of arity
  $>= 2$), propagates across unary symbols $f(t_0)$ if and only if it holds for $t_0$, and fails
  whenever $k >= 2$. Thus equality holds if and only if every function symbol in $t$ has arity at
  most $1$, and the inequality is strict otherwise.

  _Part (b)._ Induct on $t$. A constant or variable has $"size" = 1 = 2^(0 + 1) - 1$ and depth $0$.
  Let $t = f (t_0, dots, t_(k-1))$ with $1 <= k <= 2$ and put $d = "depth"(t)$, so that
  $d_i <= d - 1$ for every $i$ and the induction hypothesis gives
  $s_i <= 2^(d_i + 1) - 1 <= 2^d - 1$. Then
  $
    "size"(t)
    &= 1 + sum_i s_i \
    &<= 1 + k (2^d - 1) \
    &<= 1 + 2 (2^d - 1) \
    &= 2^(d + 1) - 1,
  $
  where the last inequality is $k <= 2$.

  For attainment, let $c$ be a variable and let $g$ be the binary function symbol of the
  signature. Put $T_0 = c$ and $T_(n+1) = g (T_n, T_n)$. Then $"depth"(T_n) = n$ and
  $"size"(T_n) = 2^(n + 1) - 1$ for all $n$, by induction: $T_(n+1)$ has a root with two
  children of depth $n$, hence depth $n + 1$, and size
  $1 + 2 (2^(n + 1) - 1) = 2^(n + 2) - 1$. So the bound is attained at every depth $d$ by
  the term $T_d$.
]


#solution(<ch01-exer-alpha-not-free>)[
  Let $R$ be a unary relation symbol and let $x != y$ be variables. The pairs
  $(x, R(x))$ and $(y, R(y))$ are distinct, because the formulas $R(x)$ and $R(y)$ are
  distinct strings. But @ch01-def-alpha, applied with $A = R(x)$ and with $y$ not free in
  $A$, gives $forall x, R(x) equiv_alpha forall y, (R(x)[y\/x])$, and
  $R(x)[y\/x] = R(y)$. So two distinct arguments of the clause
  $(x, A) |-> forall x, A$ have the same image in the quotient by $equiv_alpha$, and that
  clause is not injective there.

  On *syntactic* formulas nothing has failed: $forall x, R(x)$ and $forall y, R(y)$ are
  distinct strings, and @ch01-thm-unique-readability ensures injectivity and disjoint
  images there. Free generation fails only after passing to the $equiv_alpha$-quotient
  adopted from @ch01-def-formulas onward (MLC #("\u{00A7}")1.6), so @ch01-thm-recursion cannot be
  applied directly to formulas modulo $equiv_alpha$.

  The part of @ch01-thm-recursion that needs a separate argument is the *existence*
  half, not the uniqueness half. Uniqueness is induction on generation: a function
  agreeing on the generators and commuting with every clause is determined on the whole
  set, and this survives the quotient because $equiv_alpha$ is compatible with the
  formula-forming operations. Existence is what injectivity and disjointness provide:
  they guarantee that each element is produced by at most one clause applied to at most
  one tuple of arguments, so the recursive clauses do not clash. On the quotient the
  class of $forall x, R(x)$ is also the class of $forall y, R(y)$, so a definition by
  pattern matching must return the same value when computed from the pair
  $(x, R(x))$ and from the pair $(y, R(y))$. That is a well-definedness obligation,
  discharged by defining the function on syntactic formulas, where
  @ch01-thm-recursion applies, and then proving the value invariant under renaming bound
  variables. @ch01-prop-alpha-equiv carries this out for substitution, and the semantic
  counterpart is the invariance of satisfaction under $alpha$-renaming noted after
  @ch02-thm-substitution.
]


#solution(<ch01-exer-substitution>)[
  The term $t = y + s(z)$ has variable set ${y, z}$, and both variables force a
  renaming, each by the fourth clause of @ch01-def-substitution.

  _The outer quantifier._ In $A = forall y, exists z, (x < y and R(x, z))$ the bound
  variable is $y != x$, $y$ is a variable of $t$, and $x$ is free in the body. The fresh
  variable is the first one in $x_0, x_1, dots$ occurring in neither $t$ nor $A$; the
  variables of $A$ are $x, y, z$, so it is $x_0$. Renaming gives
  $ forall x_0, exists z, (x < x_0 and R(x, z)) . $

  _The inner quantifier._ Substituting $t$ for $x$ now meets the binder $exists z$:
  $z != x$, $z$ is a variable of $t$, and $x$ is free in the body
  $(x < x_0 and R(x, z))$. The fresh variable is the first one occurring in neither $t$
  nor that body, and since the body contains $x_0$ it is $x_1$. Hence
  $ exists x_1, ((x < x_0 and R(x, x_1))[t\/x]) = exists x_1, ((y + s(z)) < x_0 and R(y + s(z), x_1)) . $

  _The result._ Putting the two steps together,
  $ A[t\/x] = forall x_0, exists x_1, ((y + s(z)) < x_0 and R(y + s(z), x_1)) . $
  The variables $y$ and $z$ occur free in this formula, so no variable of $t$ was
  captured: the only bound variables are $x_0$ and $x_1$, and neither occurs in $t$. The
  In the result, each value for the free variables $y,z$ fixes a value of $t$;
  every choice of $x_0$ must then have some $x_1$ with $t < x_0$ and $R(t, x_1)$.

  The contrast with the naive procedure is sharp. Replacing $x$ by $t$ without renaming
  would give
$
    forall y, exists z, ((y + s(z)) < y and R(y + s(z), z)),
$
  in which the $y$
  and $z$ of $t$ have been captured by the two quantifiers. The naive result has no free
  variable, while $A[t\/x]$ has the free variables $y$ and $z$; since $equiv_alpha$
  preserves free variables, the two are not $equiv_alpha$, which is exactly why the
  renaming clauses are part of the definition.
]


#solution(<ch01-exer-finiteness>)[
  In the empty language, a structure is a bare set $X$ with equality alone.

  *(a) A second-order sentence true in exactly the finite sets.* A set $X$ is finite if and only if
  every *injective* self-map of $X$ is surjective: on a finite set this is the pigeonhole
  principle, whereas on an infinite set shifting a countably infinite subset by $+1$ is
  injective while missing its first element. Injectivity cannot be dropped, because a
  constant map on a two-element set is total and functional without being surjective.

  Let $F$ be a second-order variable of arity $2$, standing for the graph of a self-map of
  $X$. Totality and functionality together make up $"Func"(F)$:
  $ "Func"(F) " iff " quad forall x, exists y, F(x,y) quad and quad
    forall x, forall y, forall y', (F(x,y) and F(x,y')) -> y = y' , $
  and injectivity is
  $ "Inj"(F) " iff " quad forall x, forall x', forall y, (F(x,y) and F(x',y)) -> x = x' . $
  The resulting second-order sentence is
  $ forall F, (("Func"(F) and "Inj"(F)) -> forall y, exists x, F(x,y)) . $
  By the characterization above, a bare set $X$ satisfies this sentence if and only if $X$ is finite.

  *(b) No first-order axiomatization.* Suppose that some set $T$ of first-order sentences
  of the empty language had as its models exactly the finite sets. For each $n$ let
  $lambda_n$ be the first-order sentence saying that there are at least $n$ elements, which
  uses $n$ quantifiers and no non-logical symbol. Every finite subset of
  $T union {lambda_n : n in NN}$ is satisfiable: it mentions only finitely many of the
  $lambda_n$, and a finite set of that cardinality models them all together with $T$,
  because every finite set is a model of $T$. By compactness (@ch04-thm-compactness; MLC
  Theorem 5.5.2) the whole set is satisfiable, so $T$ has an infinite model, contradicting
  the assumption that all models of $T$ are finite. Hence no such first-order $T$ exists:
  this is MLC Corollary 5.5.4, and MLC Corollary 5.5.5 is its companion statement that no
  *finite* set of first-order formulas defines the infinite sets either.

  *(c) Which argument uses compactness.* Only (b) uses compactness; (a) checks the models
  of a single second-order sentence directly via the pigeonhole principle. Part (b) fails
  in second-order logic: adding the sentence of (a) to ${lambda_n : n in NN}$ yields a
  second-order theory whose finite subsets all have finite models but which has no model
  at all, so compactness itself fails for second-order logic.
]


#solution(<ch02-exer-free-vars>)[
  _Part (a)._ Prove two statements simultaneously: for a set $D$ of variables on which
  $sigma$ and $tau$ agree,

  + $t^(M, sigma) = t^(M, tau)$ for every term all of whose variables lie in $D$;
  + $M models_sigma A$ iff $M models_tau A$ for every formula $A$ with
    $op("fv")(A) subset.eq D$.

  Both are inductions, the second using the first in the atomic cases. The term case is
  immediate: a variable $v in D$ has $sigma(v) = tau(v)$, a constant is interpreted the
  same way by both assignments, and for $f (t_0, dots, t_(k-1))$ the induction
  hypothesis gives equal values componentwise. The atomic formula cases follow from the
  term case, the propositional cases from the induction hypothesis applied to the
  immediate subformulas, and the universal case is the one sketched in the text.

  For the existential case, let $A = exists x, B$, so that
  $op("fv")(A) = op("fv")(B) without {x} subset.eq D$. Let $a in |M|$. Then
  $sigma[x -> a]$ and $tau[x -> a]$ agree on $op("fv")(B)$: a variable $v in op("fv")(B)$
  either is $x$, in which case both updated assignments give it the value $a$, or lies in
  $op("fv")(A) subset.eq D$, in which case $sigma(v) = tau(v)$. Write
  $sigma_a = sigma[x -> a]$ and $tau_a = tau[x -> a]$ for the two updated assignments.
  The induction hypothesis applied to $B$ at these assignments therefore gives, for every
  $a in |M|$,
  $ M models_(sigma_a) B quad "iff" quad M models_(tau_a) B . $

  If $M models_sigma exists x, B$, any witness $a in |M|$ with $M models_(sigma_a) B$
  also satisfies $M models_(tau_a) B$ by the displayed equivalence, giving
  $M models_tau exists x, B$; the converse is symmetric.

  _Part (b)._ Take $A = R(x)$ for a unary relation symbol, let
  $M = ({0, 1}, R^M)$ with $R^M = {0}$, and let $sigma(x) = 0$, $tau(x) = 1$. The
  formula $A$ is atomic, so it has no proper subformulas and the hypothesis of (b) is
  vacuous, yet $M models_sigma A$ holds while $M models_tau A$ fails. In the atomic base
  case there is no smaller subformula to carry the induction hypothesis, so agreement on
  $op("fv")(A)$ itself (i.e., $op("fv")(A) subset.eq D$) must be assumed directly.
]


#solution(<ch02-exer-unsat>)[
  _Part (a)._ $M models not phi$ means $M models (phi -> bot)$, which by the clause for
  $->$ holds exactly when $M models phi$ fails. So a structure is a model of
  $T union {not phi}$ exactly when it is a model of $T$ and not a model of $phi$; there
  is no such structure exactly when every model of $T$ is a model of $phi$, which is
  $T models phi$ by @ch02-def-fol-semantics. The same equivalence reads
  $op("Mod")(T) subset.eq op("Mod")({phi})$ on model classes.

  _Part (b)._ Assume $T models phi$. By (a), $T union {not phi}$ has no model. Apply the
  satisfiability form in contrapositive: some finite subset $S subset.eq T union {not
  phi}$ has no model. If $not phi in S$, write $S = T_0 union {not phi}$ with
  $T_0 subset.eq T$ finite; then $T_0 union {not phi}$ has no model, so $T_0 models phi$
  by (a). If $not phi in S$ fails, then $S = T_0$ is a finite subset of $T$ with no
  model, and $T_0 models phi$ holds vacuously, since there is no model of $T_0$ to
  check.

  The case $T_0 = emptyset$ arises when $phi$ is valid. Then $T union {not phi}$ already
  has no model because ${not phi}$ has none, and the finite subset can be taken to be
  ${not phi}$ itself, so $T_0 = emptyset$ and $emptyset models phi$ is the statement
  $models phi$. Nothing in the argument requires $T_0$ to be nonempty, which is why the
  consequence form is stated for finite subsets rather than for finite nonempty ones.

  _Part (c)._ Assume the consequence form and let $T$ be a set of sentences every finite
  subset of which has a model. If $T$ had no model, then $T models bot$ would hold
  vacuously, because there is no model of $T$ that fails to satisfy $bot$. The
  consequence form would produce a finite $T_0 subset.eq T$ with $T_0 models bot$, so
  $T_0$ would have no model, contradicting the assumption. Hence $T$ has a model, proving
  that the two forms of compactness are equivalent.
]

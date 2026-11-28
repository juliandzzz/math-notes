#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 4 --- Undecidability of Validity and Presburger Arithmetic])
#solution(<cmp-exer-reduction-direction>)[
  (a) The valid inference is "$A$ undecidable implies $B$ undecidable". It is the
  fourth claim of @ch05-prop-reduction, and its proof is the contrapositive of the
  third claim: if $B$ were decidable, then $chi_A (n) = chi_B (f(n))$ would be
  computable, so $A$ would be decidable, contradicting the hypothesis. The other
  inference is invalid: undecidability of the target set does not transfer
  backwards along a reduction.

  To refute it, take $A = emptyset$, which is decidable, and $B = K$, which is
  undecidable by @ch05-thm-halting-undecidable. Fix an index $c$ of the everywhere undefined
  partial function; then $phi_c (c)$ diverges, so $c in.not K$. The constant
  function $f(n) = c$ is computable, and $n in emptyset$ is false while
  $f(n) = c in.not K$ is false, so $n in emptyset <=> f(n) in K$ for every $n$.
  Hence $emptyset <=_m K$, which shows that a reduction to an undecidable set can
  hold with a decidable source. (The empty set reduces to any non-universal $B$,
  and the universal set to any nonempty $B$, by a constant map; reductions in
  themselves are therefore cheap, and their use comes from reducing a set already
  known to be undecidable.)

  (b) The map $e |-> (e, e)$ is computable and
  $e in K <=> phi_e (e) arrow.b <=> (e, e) in H$, so $K <=_m H$. The set $K$ is
  undecidable by the direct diagonal argument of @ch05-thm-halting-undecidable: if $chi_K$ were
  computable, the partial function that outputs $0$ exactly when $chi_K (x) = 0$
  would be some $phi_e$, and then $phi_e (e)$ would converge exactly when it
  diverges. With $A = K$ undecidable and $A <=_m B$ for $B = H$, the fourth claim
  of @ch05-prop-reduction gives that $H$ is undecidable.

  (c) The data $K <=_m H$ and "$H$ is undecidable" do not license any conclusion
  about $K$, for exactly the reason displayed in (a): undecidability flows from
  the source of the reduction to the target, and here the source is the set whose
  status we want to know. What establishes the undecidability of $K$ is the separate
  diagonal argument, which is a direct self-reference and does not go through a
  reduction at all. Equivalently, the informative reduction for $K$'s hard
  undecidability is a reduction *to* $K$, and @ch05-thm-halting-complete supplies one
  from every c.e. set: since $H$ is c.e. and undecidable, $H <=_m K$ gives the
  conclusion $K$ undecidable by the valid direction.
]

#solution(<cmp-exer-presburger>)[
  Throughout, $x$ and $y$ range over $ZZ$ and $D_m (t)$ abbreviates
  $ exists u, (m dot u = t) . $

  (a) $exists x, (y < 2 dot x and 2 dot x < y + 2)$. Put $z = 2x$. The two
  inequalities say $y < z < y + 2$, and the only integer strictly between $y$ and
  $y + 2$ is $y + 1$, so the formula is equivalent to "$y + 1$ is even", that is,
  to $D_2 (y + 1)$. Explicitly: if $2x = y + 1$ then $y < 2x < y+2$; conversely
  if $y < 2x < y+2$ then $2x = y+1$ because consecutive integers differ by one.

  (b) $exists x, (y = 3 dot x and D_2 (x))$. If $y = 3x$ and $x = 2u$ then
  $y = 3 dot (2u) = 6u$, so $D_6 (y)$ holds. Conversely if $y = 6u$, take
  $x = 2u$: then $y = 3x$ and $x$ is even. Hence the formula is equivalent to
  $D_6 (y)$. The modulus is multiplied, which is the coefficient step of the
  elimination procedure: substituting $x$ into a term with coefficient $3$
  multiplies the modulus $2$ by that coefficient, and the residue condition
  survives because $6$ is a multiple of $2$.

  (c) Termination is by induction on the number of quantifiers in the input
  formula. The elimination step takes a formula $exists x, B(x)$ in which $B$ is a
  conjunction of allowed atoms and returns a quantifier-free Boolean combination
  of allowed atoms, so it removes one existential quantifier and introduces no new
  ones; iterating over the quantifier prefix from the inside out produces a
  quantifier-free formula after as many steps as there are quantifiers. Each step
  is finite: normalize coefficients using $z=L x$ together with $D_L(z)$, then
  split each congruence into finitely many possibilities for the residue of $z$,
  retaining the corresponding conditions on the parameters. The Chinese
  remainder theorem combines the fixed residues: they are compatible precisely
  when they agree modulo the greatest common divisors of their moduli, in which
  case they determine one residue class modulo the least common multiple $M$.
  A bounded list of candidates of length $M$ next to an interval endpoint
  expresses existence of a suitable integer quantifier-free.
]

#solution(<ch05-exer-primrec-practice>)[
  Throughout, "primitive recursive" refers to the class of
  @ch05-def-primrec, and we use the closure properties of
  @ch05-prop-primrec-closure and the bounded search of @ch05-thm-bounded-search
  without further comment. Two auxiliary functions are needed first, because the
  definition of binom below uses division.

  *Division.* Let $"div"(n, m)$ be the bounded search, with bound $n+1$, for the
  least $q <= n$ such that $q dot m <= n$ and $n < (q+1) dot m$, and $0$ when
  $m = 0$. The searched relation is built from multiplication and order, hence is
  primitive recursive, and definition by cases on $m = 0$ is available by closure
  under cases. So $"div"$ is primitive recursive. When $m > 0$ there is exactly
  one $q$ with $q dot m <= n < (q+1) dot m$, namely the quotient of $n$ by $m$, so
  $"div"$ is the usual quotient.

  (a) *Factorial.* The definition $0! = 1$ and $(n+1)! = n! dot (n+1)$ is
  primitive recursion with $g() = 1$ and $h(n, y) = y dot "succ"(n)$, and $h$ is
  primitive recursive because multiplication and successor are. This is
  @ch05-ex-factorial.

  (b) *Binomial coefficient.* Put
  $ binom(n, k) = cases(
      "div"(n!, k! dot (n - k)!) & "if" k <= n,
      0 & "otherwise".) $
  All ingredients are primitive recursive: factorial by (a), truncated
  subtraction and multiplication by closure, $"div"$ as above, and the case
  distinction is by the primitive recursive relation $k <= n$. The value is the
  usual binomial coefficient by the standard combinatorial identity: both sides
  count the $k$-element subsets of an $n$-element set, the right-hand side by the
  usual factorial formula. Note that this definition is *not* the Pascal
  recursion; the Pascal recursion would need two earlier values and so does not
  fit clause five directly. The factorial formula is the reason a direct
  primitive recursive definition exists.

  (c) *Powers.* The definition $f(n, 0) = 1$ and $f(n, k+1) = f(n, k) dot n$ is
  clause five with parameters: the base function is $g(n)=1$, and the step
  $h(k, y, n) = y dot n$ is primitive recursive by composition with the projections. Hence
  $(n, k) |-> n^k$ is primitive recursive.

  (d) *The $n$-th prime.* Let $p_0 = 2$ and let $p_(n+1)$ be the least prime $q$
  with $p_n < q <= p_n! + 1$, found by bounded search with bound $p_n! + 2$. Two
  facts are needed.

  First, "$q$ is prime" is a primitive recursive relation: $q$ is prime iff
  $2 <= q$ and there is no $d$ with $2 <= d < q$ dividing $q$. The relation
  $2 <= d < q and d | q$ is primitive recursive, and a bounded universal
  preserves primitive recursiveness because it is a bounded product of
  characteristic functions (or the complement of a bounded search by
  @ch05-thm-bounded-search). Hence $"isPrime"$ is primitive recursive.

  Second, the search always succeeds. For $p_n >= 2$ the number $p_n! + 1$ is
  greater than $1$, so it has a prime divisor $q$; no prime $<= p_n$ divides
  $p_n! + 1$, because each such prime divides $p_n!$ and hence cannot divide
  $p_n! + 1$. Therefore $q > p_n$ and $q <= p_n! + 1$, so the bounded search
  always finds the least prime above $p_n$. Thus $n |-> p_n$ is defined by
  primitive recursion from $g() = 2$ and this primitive recursive search
  function (using (a) and closure), and induction on $n$ shows that $p_n$ is the
  $n$-th prime.
]

#solution(<ch05-exer-flawed-ce>)[
  The argument has one correct step and one false premise.

  The correct step is the inference "$S$ c.e. and $NN without S$ c.e. implies $S$
  decidable", which is @ch05-cor-decidable-iff: given enumerations of $S$ and of
  its complement, run them in parallel and stop when the input appears in one of
  them. That is a decision procedure.

  The false premise is "the set of non-valid formulas is also c.e., because we can
  enumerate countermodels". There is no effective enumeration of countermodels,
  for two independent reasons.

  First, a countermodel may have to be infinite, and then there is no finite
  object to enumerate. Consider the sentence $sigma$ saying that a unary function
  $f$ is injective and not surjective, written with a function symbol $f$:
  $
    sigma := forall x forall y, (f(x) = f(y) \
    &-> x = y) and exists y forall x, f(x) != y.
  $
  A finite set admits no injective non-surjective self-map, so every model of
  $sigma$ is infinite, while $sigma$ itself has models (take $f(n) = n+1$ on $NN$).
  Hence $not sigma$ is not valid, and *every* structure satisfying $not not sigma =
  sigma$ is infinite. A procedure that enumerated finite structures and checked
  them would never certify the non-validity of $not sigma$. This is the failure
  of the finite model property in Part I #part-ref(<co8>, [Chapter 8]): a satisfiable first-order sentence can
  admit only infinite models.

  Second, even for a fixed infinite structure $M$ there need not be an algorithm
  deciding $M models psi$ for a given $psi$: satisfaction in an arbitrary
  structure is not effective in the codes, and nothing in the setup provides a
  presentation of $M$ on which one could compute.

  The conclusion is not merely unproved but false: validity is c.e. by the
  enumeration of derivations (Part I #part-ref(<co8>, [Chapter 8])) and undecidable by
  @ch05-thm-validity-undecidable, so by @ch05-cor-decidable-iff the complement of
  validity is *not* c.e. Making the student's conclusion follow would require an
  effective semidecision procedure for non-validity, which
  @ch05-thm-validity-undecidable rules out.
]

#solution(<ch05-exer-halting-alt>)[
  Assume, for contradiction, that the halting set
  $H = {(e, x) | phi_e (x) arrow.b}$ is decidable, with decision procedure $D$.
  We derive a decidable universal relation, contradicting
  @ch05-cor-no-universal.

  Define the binary relation $R$ by $R(e, n)$ iff $phi_e (n) arrow.b$. Given
  $(e, n)$, run $D$; since $D$ decides membership of $(e, n)$ in $H$, $R$ is
  decidable.

  We show that $R$ indexes every decidable unary set. Let $S subset.eq NN$ be
  decidable, with decision procedure $d$. Define the partial function
  $
    psi_S (n) = cases(0 & "if" d(n) = 1, "undefined" & "otherwise".)
  $
  This is partial computable: run $d$ on $n$, output $0$ if the answer is $1$, and
  diverge otherwise. So $psi_S = phi_e$ for some $e$, and for that $e$,
  $
    n in S &<=> d(n) = 1 \
    &<=> phi_e (n) arrow.b \
    &<=> R(e, n)
  $
  for all $n$. Thus $R$ is a decidable relation indexing every decidable unary
  set, which is exactly what @ch05-cor-no-universal forbids.

  Where does diagonalization enter? Entirely in the proof of
  @ch05-cor-no-universal, which applies the relation to its own index: from a
  decidable universal $R$ it forms the decidable set
  ${n | not R(n, n)}$, and the index $e$ that $R$ assigns to this set yields
  $e in S <=> not R(e, e) <=> not (e in S)$, a contradiction. The direct proof of
  @ch05-thm-halting-undecidable performs the same diagonalization concretely by
  constructing the program $g(x)$ that halts exactly when $phi_x (x)$ diverges;
  the present argument isolates the diagonal step in the corollary and observes
  that decidability of $H$ would make the whole halting relation decidable, hence
  universal. Note that no $s$-$m$-$n$ theorem is needed here: we only require an
  index for the fixed set $S$, not a computable way of passing from a program for
  $S$ to its index.
]

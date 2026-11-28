#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": appendix-section, solution, rule, proof-tree

#appendix-section([Note 4 --- Proof Theory: Sequent Calculus and Normal Forms])
#solution(<ch04-exer-countermodel>)[
  *(a) The countermodel.* Let $M = (NN, R^M)$ where $NN$ is the set of natural
  numbers and $R^M (n,m)$ holds exactly when $n <= m$. Then

  - $M models forall x, exists y, R(x,y)$: given $n$, the witness $y = n$ satisfies
    $n <= n$;
  - $M$ is not a model of $exists y, forall x, R(x,y)$: such a $y$ would be a largest
    natural number, but $n = y + 1$ gives $y + 1 <= y$, which is false.

  Thus $forall x, exists y, R(x,y)$ holds in $M$ while $exists y, forall x, R(x,y)$
  fails. By soundness (@ch04-thm-soundness-fo), any derivation of
  $exists y, forall x, R(x,y)$ from $forall x, exists y, R(x,y)$ would preserve truth in
  every structure, so this single countermodel rules out all derivations without
  inspecting syntax.

  *(b) The converse entailment.* The entailment in the other direction does hold:
$
    exists y, forall x, R(x,y) models forall x, exists y, R(x,y).
  $
  The derivation is the
  natural-deduction derivation

  ```text
  1  exists y forall x R(x,y)                 assumption
  2  | forall x R(x,c)                  assumption, c a constant
  3  | | a                        eigenvariable
  4  | | R(a,c)                   forall E 2
  5  | | exists y R(a,y)                exists I 4
  6  | forall x exists y R(x,y)               forall I 3--5
  7  forall x exists y R(x,y)                 exists E 1, 2--6
  ```

  Three side conditions govern the validity of this derivation:

  - The constant $c$ is arbitrary but fixed; the $exists E$ of line 7 discharges the
    assumption of line 2 and requires that $c$ does not occur in the conclusion
    $forall x, exists y, R(x,y)$ --- indeed the conclusion mentions no constant at all ---
    and that $c$ does not occur in the derivation of the other premise, which is the
    one-line derivation of line 1.
  - The variable $a$ is an eigenvariable for $forall I$: it must not occur free in the
    open assumptions at line 6. These are $forall x, R(x,c)$ and the still-open leaf
    $exists y, forall x, R(x,y)$ of line 1, and neither contains the variable $a$. In
    particular $a$ and $c$ are distinct symbols, which is why the two quantifier rules
    can be applied without renaming.
  - Both orders of $forall I$ and $exists E$ are valid here, provided each rule obeys
    its own eigenvariable condition. Above, $forall I$ is applied at line 6 while the
    witness assumption $forall x, R(x, c)$ is still open (valid because the
    eigenvariable $a$ does not occur in any open assumption), and $exists E$ discharges
    that assumption at line 7 (valid because $c$ does not occur in $forall x, exists y,
    R(x, y)$). Equivalently, one may introduce $a$ first, derive $exists y, R(a, y)$
    inside the $exists E$ subproof, discharge $forall x, R(x, c)$ immediately via
    $exists E$ (valid because $c$ does not occur in $exists y, R(a, y)$), and apply
    $forall I$ on $a$ last.

  The derivation uses only the introduction and elimination rules for the quantifiers,
  with no classical rule, so the entailment holds intuitionistically as well.
  Together with (a), the two sentences are not equivalent: $exists y, forall x, R(x,y)$
  implies $forall x, exists y, R(x,y)$ but not conversely.
]

#solution(<ch04-exer-compactness>)[
  Suppose, for contradiction, that $T$ is a set of sentences in the language with a
  single binary relation symbol $<$ such that the models of $T$ are exactly the
  structures in which $<$ is well-founded. Add new constants $c_0, c_1, c_2, dots$ and
  put
  $ T' = T union {c_(n+1) < c_n : n in NN}. $

  *Every finite subset of $T'$ is satisfiable.* Let $T_0 subset.eq T'$ be finite. It
  contains finitely many sentences of $T$ and finitely many of the new inequalities, and
  it mentions finitely many of the constants $c_i$; let $k$ be larger than every index
  occurring in $T_0$. Take the structure $M = (NN, <)$ and interpret $c_i^M = k - i$
  for $i <= k$, and arbitrarily for the other constants. Then for every inequality
  $c_(i+1) < c_i$ in $T_0$ we have $c_(i+1)^M = k - i - 1 < k - i = c_i^M$, and
  $M models T$ because $<$ on $NN$ is well-founded, so $M models T_0$.

  *Compactness.* By @ch04-thm-compactness, $T'$ has a model $M$. Then
  $M models T$, so $<^M$ is well-founded. But the interpretation of the new constants
  gives a strictly descending sequence
  $ c_0^M > c_1^M > c_2^M > dots , $
  which is exactly what well-foundedness forbids. This contradicts $M models T$.

  Hence no set $T$ of first-order sentences---finite or infinite---axiomatizes the
  well-founded binary relations (MLC Theorem 5.5.6). As in @ch04-ex-nonstandard,
  compactness is the essential step: every finite subset of $T'$ is modeled inside the
  well-founded structure $(NN, <)$, whereas the full set $T'$ forces an infinite
  descending chain that well-foundedness excludes.
]

#solution(<ch04-exer-semidecidability>)[
  *(a) The interleaving argument for @ch04-thm-both-re.* We first record the standard
  fact that a nonempty computably enumerable set is the range of a *total* computable
  function. Let $S$ be c.e. and nonempty, witnessed by a procedure $P$ that halts on
  input $n$ exactly when $n in S$, and fix $s_0 in S$. Enumerate the pairs $(n,k)$ in
  stages: at stage $s$ run $P$ on input $n$ for $k$ steps for each of the pairs with
  $n + k = s$. Whenever a run halts, output its input $n$, and if a stage produces no
  output, output $s_0$. The resulting function is total and computable, every output
  lies in $S$, and every $n in S$ is output at the stage at which $P$ halts on $n$
  within some number of steps. Handle $S = emptyset$ and $S = NN$ directly: each
  is decidable. Otherwise both $S$ and its complement are nonempty.

  Now let $e_0, e_1, e_2, dots$ enumerate $S$ and $f_0, f_1, f_2, dots$ enumerate its
  complement, both by total computable functions. Here is a procedure $D$ that decides
  membership in $S$. On input $n$, for $k = 0, 1, 2, dots$:

  - compute $e_k$ and $f_k$;
  - if $e_k = n$, halt and answer "yes";
  - if $f_k = n$, halt and answer "no".

  Each stage terminates because both enumerations are total. Every natural number lies
  in exactly one of $S$ and its complement,
  so $n = e_j$ for some $j$ or $n = f_j$ for some $j$. In the first case the test at
  stage $j$ succeeds and the procedure answers "yes", which is correct; in the second
  case the test at stage $j$ succeeds and answers "no", which is correct. The two tests
  cannot both succeed at the same stage, since the ranges of $e$ and $f$ are disjoint.
  Hence $D$ halts on every input with the right answer, and $S$ is decidable. Note that
  $D$ is obtained *effectively* from the two enumerations: the argument is uniform, and
  this is what makes it usable in (b) and (c).

  *(b) Why this is not a decision procedure for theoremhood.* The procedure of
  @ch04-thm-proof-enumeration enumerates candidate strings by total string length and prints the conclusion
  of each. Given a sentence $phi$, run it and halt with "yes" when $phi$ is printed.
  If $phi$ is a theorem, this happens at some finite stage, because some derivation of
  $phi$ is enumerated. If $phi$ is not a theorem, the procedure never halts: at every
  finite stage the outcome "no derivation of $phi$ among the ones checked so far" is
  entirely compatible with $phi$ having a longer derivation, and there is no stage at
  which the accumulated evidence warrants the answer "no". A decision procedure must
  halt with the correct answer on *both* kinds of input; an enumeration provides
  certificates only for membership.

  What extra information would repair this? Exactly a computable bound. Suppose there
  were a computable function $B$ such that, whenever $phi$ is a theorem, it has a
  derivation of length at most $B(phi)$. Then the algorithm that searches all sequences
  of length at most $B(phi)$ and answers "yes" if one is a derivation of $phi$ and "no"
  otherwise is a decision procedure: the check of each candidate is decidable by
  @ch04-thm-decision-step, the search is finite, and the bound guarantees that a theorem
  is never missed. Conversely, a decision procedure for theoremhood yields such a bound
  computably: run it, and if it answers "yes" search for the first derivation and take
  its length; if it answers "no" take $B(phi) = 0$. So *a decision procedure is
  equivalent to a total computable bound on the length of the shortest proof*,
  and the enumeration by itself supplies no such bound: as a partial function
  defined only on theorems, the shortest-proof-length function is partial
  computable (by enumerating derivations until one concludes $phi$), but it
  admits no total computable upper bound or total computable extension, since
  any such bound would decide theoremhood.

  There is an equivalent reformulation. By the criterion in @ch04-thm-both-re, $S$ is decidable whenever
  $S$ and its complement are both c.e.; hence a decision procedure for theoremhood is
  the same thing as a semi-decision procedure for *non*-theoremhood, for instance an
  effective enumeration of countermodels, or a refutation procedure. In the
  propositional case such a procedure exists --- there are finitely many valuations, so
  truth tables decide validity --- and this is exactly why the failure is a first-order
  phenomenon. In the first-order case, as noted in @ch04-thm-undecidable, no
  semi-decision procedure for non-theoremhood exists.

  *(c) A c.e. set that is not decidable.* Let
  $K = {n : phi_n (n) arrow.b}$, where $phi_0, phi_1, dots$ is a computable enumeration
  of the partial computable functions; thus $n in K$ exactly when the $n$-th program
  halts on input $n$. Part III #part-ref(<ch05>, [Chapter 2]) develops this material. $K$ is c.e.: dovetail over the
  pairs $(n,k)$, simulating $phi_n$ on input $n$ for $k$ steps, and output $n$ when the
  simulation halts. $K$ is not decidable: if it were, the partial function $h$ with
  $h(n)$ undefined for $n in K$ and $h(n) = 0$ for $n in.not K$ would be computable,
  say $h = phi_e$; then $e in K$ iff $phi_e (e)$ halts iff $h(e)$ halts iff
  $e in.not K$, a contradiction.

  Thus enumerating $K$ provides only one-sided membership certificates: by (a), an
  effective enumeration of the complement of $K$ would make $K$ decidable.
  First-order theoremhood exhibits the same asymmetry: finite derivations certify
  provability, whereas by soundness a countermodel suffices to refute it, and by
  completeness every nonconsequence has a countermodel. Such countermodels do not
  give a uniform semidecision procedure for non-theoremhood.
  Thus $T tack.r phi$ if and only if $T models phi$ equates two relations without deciding either.
]

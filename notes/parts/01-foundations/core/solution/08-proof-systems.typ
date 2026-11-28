#import "/notes/common/references.typ": note-ref
#import "/notes/common/template.typ": appendix-section, solution, rule, proof-tree
#import "/notes/common/tables.typ": data-table

#appendix-section([Chapter 8 --- Proof Systems and Metatheory])
#solution(<ch03-exer-hilbert-derivation>)[
  Write $a = A -> B$ and $b = B -> C$ for the two hypotheses. The derivation *from
  hypotheses* is five lines, and every line is either a hypothesis or an MP step:

  #set text(size: 9.5pt)
  #data-table(
    (
      ([1], [$A -> B$], [hypothesis $a$]),
      ([2], [$A$], [hypothesis]),
      ([3], [$B$], [MP 1, 2]),
      ([4], [$B -> C$], [hypothesis $b$]),
      ([5], [$C$], [MP 4, 3]),
    ),
    columns: (auto, auto, 1fr),
    header: ([Line], [Formula], [Justification]),
    size: 9.5pt,
  )

  The deduction theorem (@ch03-thm-deduction) removes the hypotheses in order $A$,
  then $b$, then $a$. Discharging $A$ replaces each line $B_i$ of $B_0, dots, B_(n-1)$
  by a block deriving
  $ A -> B_i : $

  - if $B_i$ is a hypothesis $X$, the block is $X$, then the instance
    $X -> (A -> X)$ of (K), then $A -> X$ by MP;
  - if $B_i = A$, the block is a derivation of $A -> A$, for instance the five lines of
    @ch03-ex-hilbert-id;
  - if $B_i$ comes by MP from $B_k$ and $B_j = (B_k -> B_i)$, then the two blocks
    already give $A -> B_k$ and $A -> (B_k -> B_i)$; add the instance
    $(A -> (B_k -> B_i)) -> ((A -> B_k) -> (A -> B_i))$ of (S) and apply MP twice,
    obtaining $A -> B_i$.

  Applying these three clauses to lines 1--5 yields the following derivation of $A -> C$
  from $a$ and $b$, with each (K) and (S) substitution recorded explicitly:

  #set text(size: 9pt)
  #data-table(
    (
      ([1], [$A -> B$], [hypothesis $a$]),
      ([2], [$(A -> B) -> (A -> (A -> B))$], [(K) with $X = A -> B$]),
      ([3], [$A -> (A -> B)$], [MP 1, 2]),
      ([4], [$A -> A$], [identity lemma, @ch03-ex-hilbert-id]),
      ([5], [$(A -> (A -> B)) -> ((A -> A) -> (A -> B))$], [(S) with $X = A$, $Y = A$, $Z = B$]),
      ([6], [$(A -> A) -> (A -> B)$], [MP 3, 5]),
      ([7], [$A -> B$], [MP 6, 4]),
      ([8], [$B -> C$], [hypothesis $b$]),
      ([9], [$(B -> C) -> (A -> (B -> C))$], [(K) with $X = B -> C$]),
      ([10], [$A -> (B -> C)$], [MP 8, 9]),
      ([11], [$(A -> (B -> C)) -> ((A -> B) -> (A -> C))$], [(S) with $X = A$, $Y = B$, $Z = C$]),
      ([12], [$(A -> B) -> (A -> C)$], [MP 10, 11]),
      ([13], [$A -> C$], [MP 12, 7]),
    ),
    columns: (auto, auto, 1fr),
    header: ([Line], [Formula], [Justification]),
    size: 9pt,
  )

  Lines 2, 3 are the (K)-block of hypothesis $a$; lines 4, 5, 6, 7 are the block of the
  MP step concluding $B$; lines 8--10 are the (K)-block of $b$; lines 11--13 are the block
  of the MP step concluding $C$. Strictly, a Hilbert derivation may not cite
  @ch03-ex-hilbert-id as a line; if it is inlined, line 4 is replaced by the five-line
  derivation of that theorem, and no hypothesis is added at any point.

  Discharging $b$ and then $a$ repeats the same three-clause block expansion twice,
  multiplying the length by roughly a factor of three per discharge without introducing
  any new rule shape; the final pass reuses two (S) instances of the same form as
  line 11 with $a$ in place of $X$.

  Because neither $(perp)$ nor (DNE) enters at any stage,
  $(A -> B) -> ((B -> C) -> (A -> C))$ belongs to the minimal fragment (hence also to
  intuitionistic and classical logic). The blowup from five hypothetical lines to the
  closed Hilbert derivation illustrates the cost of encoding discharge through (K) and
  (S).
]

#solution(<ch03-exer-lk>)[
  We use the rules of @ch03-def-lk (in #note-ref(<adv02>, [Extended Note 4])) and write $=>$ for the sequent arrow. Take $A$ and $B$ to be distinct propositional letters when checking the subformula claim in (c).

  *(a) $A -> (B -> A)$, cut-free.* Two right implications and an axiom suffice; no
  structural rule is needed:

  ```text
  1  A, B => A           Ax
  2  A => B -> A          ->R 1
  3  => A -> (B -> A)      ->R 2
  ```

  In line 2 the context is $Gamma = {A}$, $Delta = emptyset$ and the principal formula
  is $B -> A$; in line 3 the context is empty.

  *(b) $(A and B) -> (B and A)$, cut-free.* Again no structural rule is used:

  ```text
  1  A, B => B             Ax
  2  A, B => A             Ax
  3  A, B => B /\ A         /\R 1, 2
  4  A /\ B => B /\ A        /\L 3
  5  => (A /\ B) -> (B /\ A)  ->R 4
  ```

  Line 3 is $and R$ with the two premises keeping the same context $A, B$; line 4
  replaces the two antecedent formulas by their conjunction.

  *(c) $A -> (B -> A)$ with a cut.* We prove the lemma $A or not A$ once, by the
  cut-free derivation of @ch03-ex-cutfree-lem, and use it. The cut formula is
  $ C = A or not A : $

  ```text
  1   B, A, A => A            Ax
  2   A, A => B -> A           ->R 1
  3   A => A -> (B -> A)        ->R 2
  4   B, A, ~A => A           Ax
  5   A, ~A => B -> A          ->R 4
  6   ~A => A -> (B -> A)       ->R 5
  7   A \/ ~A => A -> (B -> A)   \/L 3, 6
  8   => A \/ ~A, A -> (B -> A)  WR on the excluded-middle derivation
  9   => A -> (B -> A)          Cut 8, 7
  ```

  The two branches of $or L$ in line 7 derive the same succedent from the two disjuncts;
  line 8 weakens the right side of the cut-free derivation of $A or not A$ from
  @ch03-ex-cutfree-lem so that the cut can be applied; line 9 is the cut.

  Only the third derivation is not cut-free, and its cut formula $C = A or not A$ is not
  a generalized subformula of the endsequent $arrow.r.double A -> (B -> A)$: the
  endsequent mentions only $A$ and $B$, while $C$ mentions a disjunction of $A$ with
  $A -> perp$. This is exactly the phenomenon isolated in @ch03-thm-subformula, which
  forbids $C$ from occurring in any cut-free derivation of the endsequent. By
  @ch03-thm-cut-elimination the endsequent nevertheless has a cut-free derivation,
  namely the three-line derivation of (a). One cannot obtain (a) from (c) merely by
  deleting whole lines verbatim, because the cut formula $C$ (and its disjuncts)
  appears in the contexts of (c); however, in this particular derivation the cut
  formula plays no real role, so keeping the branch in lines 4--6 and uniformly
  stripping the unused antecedent $not A$ yields $B, A arrow.r.double A$ (Ax),
  $A arrow.r.double B -> A$ ($-> R$), and $arrow.r.double A -> (B -> A)$ ($-> R$),
  reusing every rule of that branch verbatim. In general cut elimination, when the cut
  formula is genuinely used on both sides, removing the cut requires transforming and
  sometimes duplicating subderivations rather than just pruning unused context.
]

#solution(<ch03-exer-proof-term>)[
  Throughout, $not X$ abbreviates $X -> perp$, and we write terms in the notation of
  @ch03-def-proof-term (in #note-ref(<adv02>, [Extended Note 4])).

  *(a) $(A -> B) -> (not B -> not A)$.* The term is
  $lambda x. lambda y. lambda a. y (x a)$, and it is read off the derivation, which we
  annotate with the term at every node:

  #proof-tree(rule(
    name: [$-> I (x)$],
    rule(
      name: [$-> I (y)$],
      rule(
        name: [$-> I (a)$],
        rule(
          name: [$-> E$],
          rule(name: [$-> E$], [$[x : A -> B]$], [$[a : A]$], $x a : B$),
          [$[y : not B]$],
          $y (x a) : perp$,
        ),
        $lambda a. y (x a) : not A$,
      ),
      $lambda y. lambda a. y (x a) : not B -> not A$,
    ),
    $
      lambda x. lambda y. lambda a. y (x a) : (A -> B) -> (not B -> not A),
    $
  ))

  The three leaves are assumptions, and each of the three $-> I$ steps binds the
  variable labeling the leaf it discharges: $a$, then $y$, then $x$. The conclusion has
  no free variables, so the typing context of the term is empty, corresponding to the
  fact that the derivation has no open assumptions. In Lean the same term is
  `fun x y a => y (x a)`, whose type is `(A -> B) -> (~B -> ~A)` when `~B` is written as
  ``B -> False``.

  *(b) $A -> A$.* The derivation is a single leaf discharged by $-> I$, and the term is
  the identity $lambda a. a$, in Lean `fun a => a`. For fixed distinct propositions
  $A, B$ (say $A = top, B = perp$), the term of (a) expects an input of type $A -> B$
  and cannot be applied directly to `fun a => a : A -> A`; specializing $B$ to $A$ in
  (a) gives type $(A -> A) -> (not A -> not A)$, and applying it to the term of (b)
  then type-checks and yields $lambda y. lambda a. y a : not A -> not A$, the
  term-level statement that the corresponding formulas compose.

  *(c) Cut and substitution.* On proof terms the cut rule is *substitution*. Given a
  derivation of $C$ from $Gamma$ with term $t$, and a derivation of $D$ from
  $Gamma' union {C}$ with term $s$ in which the variable $z : C$ labels the discharged
  leaf, the cut on $C$ produces the term $s[t\/z]$ of type $D$: a proved lemma is used
  by substituting its proof for its uses, which is the term-level counterpart of the
  transitivity in @co8.

  The reduction step generated in the principal case is $beta$-reduction. Suppose the
  left premise ends in $-> I$ and the right premise uses $C$ as the major premise of
  $-> E$: then $C = U -> V$, the left term is $lambda z. u$ with $u : V$ under
  $z : U$, and the right term applies the cut formula to an argument $s : U$. The cut
  term is $(lambda z. u) s$, and the reduction step of @ch03-def-normal replaces it by
  $u[s\/z]$, which is exactly $beta$-reduction. The same analysis for the other
  connectives gives the other detour eliminations: a cut on $A and B$ introduced by
  $and I$ and eliminated by $and E_1$ reduces to a projection of the pair, a cut on
  $and I$ and eliminated by $and E_1$ reduces to a projection of the pair; a cut on
  $A or B$ with a chosen injection reduces to substitution into the corresponding
  case branch. Falsity has no introduction rule, so there is no corresponding
  introduction-elimination detour for $perp$.
]

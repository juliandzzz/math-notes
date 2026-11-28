#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Note 1 --- Advanced Type Theory])
#solution(<ch07-exer-universe>)[
  (a) By @ch07-thm-girard, a type universe containing itself ($op("Type") : op("Type")$)
  and closed under impredicative quantification and function spaces allows
  encoding the collection of all well-ordered types inside the universe itself.
  The order type $alpha$ of all well-orderings then becomes an element of that same
  universe, making it order-isomorphic to a *proper initial segment* of itself
  (equivalently, $alpha < alpha$ as ordinals)---which is impossible for any
  well-ordering and reproduces Burali--Forti's paradox. (By contrast, merely
  embedding strictly into a proper *subset* is harmless, as $n |-> n + 1$ on $NN$
  shows.)

  (b) For `Prop` in Lean, two things break the paradox. First, `Prop` does
  *not* satisfy `Prop : Prop`; instead `Prop : Type 0`, so `Prop` sits strictly
  below the `Type` hierarchy even though universal quantification over arbitrary
  types remains inside `Prop`. Second, `Prop` is proof-irrelevant and cannot
  eliminate arbitrarily into `Type` (@ch09-ex-prop-elim), so no non-trivial
  type-level well-ordering of types can be extracted from propositions.

  (c) Consider the polymorphic identity function. Written at bare `Type` (which
  in Lean means `Type 0`):
  ```lean
  def id0 (alpha : Type) (x : alpha) : alpha := x
  ```
  Because Lean's universe hierarchy is non-cumulative (@ch09-def-universe), `id0`
  accepts `Nat : Type 0` but rejects `id0 Type Nat` or `id0 (Type -> Type) ...`,
  since `Type : Type 1` does not belong to `Type 0`. Declaring `universe u` and
  `(alpha : Type u)` makes the definition universe-polymorphic so it instantiates
  at any level `u`.
]

#solution(<ch07-exer-eta>)[
  (a) Take $t := f x$ in the context $f : A -> A -> B, x : A$, where
  $x in "fv"(t)$. Then $(lambda x. (f x) x)$ is well-typed of type $A -> B$,
  and applying it to $a : A$ reduces by $beta$ to $(f a) a$, whereas applying
  $t = f x$ to $a$ gives $(f x) a$, which leaves the free variable $x$
  unsubstituted. Thus unrestricted $eta$-reduction changes meaning and is
  unsound.

  (b) Suppose $x in.not "fv"(t)$. If $Gamma tack.r t : A -> B$, then by
  $alpha$-renaming $x$ if needed so $x in.not "dom"(Gamma)$, weakening gives
  $Gamma, x : A tack.r t : A -> B$. Together with $Gamma, x : A tack.r x : A$
  by (var), (imp elim) gives $Gamma, x : A tack.r t x : B$, and (imp intro)
  gives $Gamma tack.r lambda x. t x : A -> B$. Conversely, if
  $Gamma tack.r lambda x. t x : C$, inversion on (imp intro) gives $C = A -> B$
  with $Gamma, x : A tack.r t x : B$, and inversion on (imp elim) gives
  $Gamma, x : A tack.r t : D -> B$ and $Gamma, x : A tack.r x : D$, forcing
  $D = A$. Since $x in.not "fv"(t)$, strengthening drops the unused
  assumption $x : A$ to yield $Gamma tack.r t : A -> B$.

  (c) In the categorical semantics of simply typed lambda calculus (a
  Cartesian closed category), morphisms $Gamma arrow.r B^A$ correspond
  bijectively to morphisms $Gamma times A arrow.r B$ via currying $Lambda$
  and evaluation $"ev" : B^A times A arrow.r B$. While $beta$-conversion
  expresses the computation law $"ev" compose (Lambda(g) times "id"_A) = g$,
  $eta$-conversion expresses the *uniqueness* law
  $f = Lambda("ev" compose (f times "id"_A))$: a morphism into an exponential
  is uniquely determined by its evaluation.

  In higher-order logic and Lean, this uniqueness principle splits into two
  distinct notions:
  - *Definitional $eta$-conversion:* `fun x => f x` is definitionally equal to
    `f` ($x in.not "fv"(f)$), so `(fun x => f x) = f` is proved immediately by
    `rfl` in Lean's kernel.
  - *Propositional function extensionality:* two functions with different
    implementations that agree pointwise---for example `fun n : Nat => n + 0`
    and `fun n : Nat => 0 + n`---have distinct $beta eta$-normal forms and are
    *not* definitionally equal. Proving them equal requires the propositional
    principle `funext : (forall  x, f x = g x) -> f = g` (derived from `Quot.sound`
    in @ch09-def-classical-axioms) together with an inductive proof of
    `n + 0 = 0 + n`.
]
#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 1 --- Categories and Morphisms])

#solution(<co2-exer-monoid>)[
  *(a) The two constructions are inverse to one another.* Let $upright("C")$ be a
  category with exactly one object $bullet$, and assume it is locally small, so
  that the hom-collection $upright("C")(bullet, bullet)$ is a set; write
  $M = upright("C")(bullet, bullet)$. Define a multiplication on $M$ by
  $g dot f = g compose f$, and take $e = "id"_bullet$. Then $dot$ is associative
  by the associativity axiom, and $e$ is a unit by the unitality axiom: for
  $f in M$, $e dot f = "id"_bullet compose f = f$ and
  $f dot e = f compose "id"_bullet = f$. So $(M, dot, e)$ is a monoid.

  Conversely, let $(M, dot, e)$ be a monoid. Define a category with the single
  object $bullet$, with $upright("C")(bullet, bullet) = M$, with
  $"id"_bullet = e$, and with composition the multiplication: $g compose f = g dot f$.
  Associativity of composition is associativity of $dot$, and the two unit laws
  are the two unit laws of the monoid, so both axioms of @co2-def-category hold.
  The two constructions undo each other once the single object is identified with
  $bullet$: recovering the multiplication from the composition returns $dot$, and
  recovering the composition from the multiplication returns the same composition. The
  object type of a one-object category need not literally be $"Unit"$, but its sole object
  determines the identification with $"Unit"$. Thus recovering the category from its
  endomorphism monoid recovers it up to isomorphism of categories.

  *(b) Isomorphisms are the units.* Let $upright("C")$ be a one-object category with
  monoid $M = upright("C")(bullet, bullet)$ as above. A morphism $f in M$ is an
  isomorphism in the sense of @co2-def-iso exactly when there is $g in M$ with
  $g dot f = e$ and $f dot g = e$, that is, exactly when $f$ is a unit of $M$ with
  two-sided inverse $g$. Neither equation is redundant: in a general monoid a
  one-sided inverse need not be two-sided, and @co2-def-iso requires both
  equations precisely so that $g$ is a two-sided inverse.

  Consequently $upright("C")$ is a groupoid exactly when every element of $M$ is a
  unit, that is, exactly when $M$ is a group. Under the correspondence of (a), this
  says that the one-object groupoids are precisely the groups, and the categorical
  inverse of @co2-def-iso is the group inverse. By @co2-prop-inverse-unique the
  inverse of $f$ is unique, which is the usual statement that a group element has a
  unique inverse.
]

#solution(<co2-exer-iso-equiv>)[
  *(a) Identities.* The morphism $"id"_A : A -> A$ is an isomorphism, with inverse
  $"id"_A$: by unitality,
  $"id"_A compose "id"_A = "id"_A$, and the two required equations are the same
  equation. So $A tilde.eq A$ for every object $A$.

  *(b) Symmetry.* Suppose $f : A -> B$ is an isomorphism with inverse
  $f^(-1) : B -> A$, so that $f^(-1) compose f = "id"_A$ and
  $f compose f^(-1) = "id"_B$. Read with the roles of $f$ and $f^(-1)$ exchanged,
  the same two equations say that $f$ is an inverse of $f^(-1)$: they become
  $f compose f^(-1) = "id"_B$ and $f^(-1) compose f = "id"_A$, which are exactly
  the equations required for $f^(-1)$ to be an isomorphism. Hence
  $A tilde.eq B$ implies $B tilde.eq A$.

  *(c) Transitivity.* Let $f : A -> B$ and $g : B -> C$ be isomorphisms, with
  inverses $f^(-1)$ and $g^(-1)$. We claim that $g compose f : A -> C$ has inverse
  $f^(-1) compose g^(-1) : C -> A$. Indeed, using associativity and then the
  inverse equations,
  $ (f^(-1) compose g^(-1)) compose (g compose f) = f^(-1) compose (g^(-1) compose g) compose f = f^(-1) compose "id"_B compose f = f^(-1) compose f = "id"_A , $
  and symmetrically
  $ (g compose f) compose (f^(-1) compose g^(-1)) = g compose (f compose f^(-1)) compose g^(-1) = g compose "id"_B compose g^(-1) = g compose g^(-1) = "id"_C , $
  so $g compose f$ is an isomorphism, and $A tilde.eq C$.

  *(d) The equivalence relation, and the role of uniqueness.* Parts (a), (b) and
  (c) are reflexivity, symmetry and transitivity for the relation $tilde.eq$ on
  the objects of $upright("C")$, so that relation is an equivalence relation.
  None of the three constructions needs @co2-prop-inverse-unique: (a) uses
  $"id"_A$, (b) exchanges the forward morphism with the inverse, and (c) composes
  the forward morphisms and composes the inverses in the reverse order. Each uses
  only the inverse *data* carried by an element of $"Iso"(A, B)$, not a canonical
  choice of inverse.

  Uniqueness enters only in the notation. Writing $f^(-1)$ presumes that the
  inverse is well defined, and @co2-prop-inverse-unique is exactly what makes it
  independent of the chosen element of $"Iso"(A, B)$; the same applies to
  $f^(-1) compose g^(-1)$ in (c). Once uniqueness is available, the isomorphisms
  constructed in (b) and (c) are the same for every choice of inverse, so they are
  functions of the isomorphism rather than of an arbitrary inverse.
]

#solution(<co2-exer-dual-mono>)[
  *(a) Monicity in $upright("C")$ is epicity in $upright("C")^"op"$.* By
  @co2-def-mono-epi, $f$ is a monomorphism in $upright("C")$ when, for every
  object $X$ and all morphisms
  $g, h : X -> A$ of $upright("C")$,
  $ f compose g = f compose h quad "implies" quad g = h . $

  By @co2-def-opposite, $f$ is a morphism $B -> A$ of $upright("C")^"op"$, and a morphism of
  $upright("C")^"op"$ with domain $A$ and codomain $X$ is exactly a morphism
  $X -> A$ of $upright("C")$, since
  $upright("C")^"op"(A, X) = upright("C")(X, A)$. So the epimorphism condition for $f$
  in $upright("C")^"op"$ reads: for every $X$ and all $g, h : X -> A$ in $upright("C")$,
  $ g compose^"op" f = h compose^"op" f quad "implies" quad g = h , $
  and by the definition of the opposite composition
  $g compose^"op" f = f compose g$ and $h compose^"op" f = f compose h$. The
  condition is therefore literally the condition displayed above, and the two
  properties are the same property of $f$.

  *(b) Thin categories.* Let $upright("C")$ be thin, that is, every hom-collection
  has at most one element. The opposite category has the same hom-collections,
  $upright("C")^"op"(A, X) = upright("C")(X, A)$, so $upright("C")^"op"$ is thin as well.
  In a thin category every morphism is a monomorphism: given $g, h : X -> A$, both
  lie in the same hom-collection, which has at most one element, so $g = h$
  before any hypothesis is used. Applying (a) to the thin category
  $upright("C")^"op"$ turns this into the statement that every morphism of
  $upright("C")$ is an epimorphism. Equivalently, the statement "every morphism is
  mono" is dual to "every morphism is epi", and thinness is self-dual, so proving
  one version proves both.

  *(c) Two examples in $upright("Set")$.* Let $NN = {0, 1, 2, dots}$ and let
  $s : NN -> NN$ be the successor, $s(n) = n + 1$. It is injective, hence mono in
  $upright("Set")$, and it is not surjective, hence not epi: the functions
  $u, v : NN -> {0, 1}$ with $u$ constant $0$ and $v$ the characteristic function
  of ${0}$ satisfy $u compose s = v compose s$, since $s(n) != 0$ for every
  $n$, but $u != v$, since $u(0) = 0$ while $v(0) = 1$. For the other
  direction let $c : {0, 1} -> {0}$ be the constant map, which is surjective, hence
  epi, and not injective, hence not mono: the two maps $0, 1 : {dot} -> {0, 1}$
  satisfy $c compose 0 = c compose 1$ while $0 != 1$. So in $upright("Set")$ neither
  of mono, epi implies the other, and mono together with epi is exactly
  bijectivity, which is isomorphy (@co2-ex-iso).
]

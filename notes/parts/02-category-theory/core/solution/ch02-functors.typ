#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 2 --- Functors and Natural Transformations])

#solution(<co2-exer-hom-powerset>)[
  Write $2 = {0, 1}$. *(a)* At the empty set, $op("Hom")_"Set" (2, emptyset)$ is empty, while
  $cal(P) (emptyset) = {emptyset}$ is a singleton. Thus the covariant direct-image powerset
  functor is not naturally isomorphic to $op("Hom")_"Set" (2, -)$.

  *(b) Contravariance.* For each set $X$, define
  $ Phi_X : op("Hom")_"Set" (X, 2) -> cal(P) (X), quad f mapsto f^(-1) ({1}), $
  with inverse $S mapsto chi_S$, the characteristic function of $S subset.eq X$. These are
  inverse bijections because a function into $2$ is determined by, and determines, the
  preimage of $1$. For $g : X -> Y$ and $f : Y -> 2$, naturality is
  $
    P^op (g) (Phi_Y (f))
    &= g^(-1) (f^(-1) ({1})) \
    &= (f compose g)^(-1) ({1}) = Phi_X (op("Hom")_"Set" (-, 2) (g) (f)).
  $
  Hence $Phi$ is a natural isomorphism $op("Hom")_"Set" (-, 2) tilde.eq P^op$.

  *(c) Yoneda.* The contravariant powerset functor is represented by $2$, via the natural
  isomorphism in (b). The Yoneda lemma says that natural transformations out of a representable
  functor are determined by their value at the identity; for $op("Hom")_"Set" (-, 2)$, they
  correspond to elements of the target functor at $2$. Both functors compared in (a) are
  covariant; the obstruction there is their different values at the empty set. Using inverse
  image instead of direct image changes the variance and gives the representation in (b).
]

#solution(<co2-exer-list-naturality>)[
  Let $L : "Set" -> "Set"$ be the list functor, with $L (f)$ acting entrywise.

  *(a)* For a list $ell = [x_1, dots, x_n]$ and a map $f : X -> Y$,
  $ op("rev") (L (f) (ell)) = [f (x_n), dots, f (x_1)] = L (f) (op("rev") (ell)), $
  which is the naturality square of $op("rev") : L -> L$ at $f$.

  *(b)* Define $op("length")_X : L (X) -> NN$ by $op("length") ([]) = 0$ and
  $op("length") (x :: ell) = 1 + op("length") (ell)$. The constant functor $Delta_NN$ at
  $NN$ acts on every morphism as $1_NN$. Naturality asks for
  $op("length")_Y (L (f) (ell)) = op("length")_X (ell)$, which follows by induction on
  $ell$: both sides are $0$ for $[]$, and the step is

  $
    1 + op("length") (L (f) (ell)) = 1 + op("length") (ell)
  $

  by the induction hypothesis.

  *(c)* A natural transformation $L -> 1_"Set"$ would have a component at the empty set
  $emptyset$, a function $L (emptyset) -> emptyset$. But $L (emptyset)$ contains the empty
  list, so no function from it to $emptyset$ exists. Hence the "first element" operation
  cannot be natural.

  *(d)* Equip $"Option"$ with the functor structure $op("Option") (f) (op("some") (x)) =
  op("some") (f (x))$ and $op("Option") (f) (op("none")) = op("none")$, and define
  $op("head") ([]) = op("none")$, $op("head") (x :: ell) = op("some") (x)$. Then

  $
    op("head") (L (f) (ell)) = op("Option") (f) (op("head") (ell))
  $

  By cases on $ell$: both
  sides are $op("none")$ for $[]$, and both are $op("some") (f (x))$ for $x :: ell$. The failure in
  (c) disappears because $"Option" (X)$ has an element, $op("none")$, that can serve as the value
  at the empty list, and the functor structure maps it to $op("none")$ again, which is exactly
  naturality at $[]$.
]

#solution(<co2-exer-strictness>)[
  *(a)* Let $F : C -> D$ and $G : D -> C$ be functors with $G compose F = 1_C$ and
  $F compose G = 1_D$. Then the unit $1_C -> G compose F$ and the counit
  $F compose G -> 1_D$ may be taken to be the identity natural transformations, which are
  natural isomorphisms; hence $F$ is an equivalence with quasi-inverse $G$.

  *(b)* Let $F : C -> D$ be an equivalence, bijective on objects. Define the object function
  of $G$ to be inverse to that of $F$, so $G (F A) = A$ and $F (G X) = X$. Since $F$ is fully faithful
  (@co2-thm-equivalence-characterization), each function
  $op("Hom")_C (G X, G Y) -> op("Hom")_D (X, Y)$, $f mapsto F f$, is a bijection; define $G$
  on morphisms as its inverse. Functoriality of $G$ follows from that of $F$ and faithfulness
  of $F$: for composable $g, h$ in $D$ one has

  $
    F (G (h compose g)) &= h compose g \
    &= F ((G h) compose (G g)),
  $

  hence
  $G (h compose g) = (G h) compose (G g)$, and similarly $G (1_X) = 1_(G X)$ because
  $F (1_(G X)) = 1_X = F (G (1_X))$. On objects the two composites are the identities by
  construction; on morphisms,
  $G (F f) = f$ and $F (G g) = g$ hold because the bijections are inverse to each other. So
  $G compose F = 1_C$ and $F compose G = 1_D$, and $F$ is an isomorphism of categories.

  *(c) No.* The inclusion $I : "Sk" -> "FinSet"$ is an equivalence by
  @co2-ex-skeleton-equivalence, but no isomorphism of categories exists. In $"Sk"$,
  isomorphic objects are equal: a bijection $op("Fin") (n) -> op("Fin") (m)$ implies $n = m$.
  In $"FinSet"$, the distinct singleton sets ${0}$ and ${1}$ are isomorphic. An isomorphism
  of categories from $"FinSet"$ to $"Sk"$ would send these to isomorphic, hence equal,
  objects, in contradiction with injectivity on objects.
]

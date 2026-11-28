#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Lawvere's Fixed-Point Theorem and the Curry--Howard--Lambek Correspondence <p3-note-lawvere-lambek>

Across Part I and Part III, diagonalization recurs in Cantor's theorem, G#("\u{00F6}")del's diagonal lemma, Tarski's undefinability of truth, the halting problem, and the $Y$-combinator. In each case a coding or representation lets an object be evaluated at its own index. The diagonal operation can then produce a contradiction or construct a fixed point.

Lawvere's 1969 fixed-point theorem isolates this pattern in categories with products. We first explain its relation to Cartesian closed categories, the categorical semantics of the simply typed $lambda$-calculus, and then distinguish the applications that follow directly from the theorem from the related syntactic construction in arithmetic.

== Cartesian Closed Categories and the Lambek Equivalence <p3-lcl-sec-ccc>

#definition("Cartesian closed category")[
  A category $cal(C)$ is *Cartesian closed* (a *CCC*) if it has:
  + a terminal object $1$ (for every object $A$, there is a unique morphism $!_A : A -> 1$);
  + binary products $A times B$ for all objects $A, B in cal(C)$;
  + *exponential objects* $B^A$ for all objects $A, B in cal(C)$, meaning that the functor $(-) times A : cal(C) -> cal(C)$ admits a right adjoint $(-)^A : cal(C) -> cal(C)$ (#part-ref(<co2-def-adjunction>, [Part II Chapter 5])).
  Explicitly, there is a natural bijection (called *currying*)
  $
    op("curry") : op("Hom")_cal(C) (C times A, B) tilde.equiv op("Hom")_cal(C) (C, B^A),
  $
  whose counit is the *evaluation morphism* $op("ev")_(A, B) : B^A times A -> B$, characterized by the universal property that for every $g : C times A -> B$, the curried map $op("curry")(g) : C -> B^A$ is the unique morphism satisfying
  $
    op("ev")_(A, B) compose (op("curry")(g) times "id"_A) = g.
  $
] <p3-lcl-def-ccc>

#example("Canonical Cartesian closed categories")[
  + $op("Set")$ is a CCC with $1 = {*}$, Cartesian product $A times B$, and function space $B^A = op("Hom")_op("Set") (A, B)$.
  + Every *Heyting algebra* $(H, <=)$ (in particular every Boolean algebra) viewed as a thin category (#part-ref(<extF-order-theory>, [Part II Extended Note 6])) is a CCC: $1 = top$, $a times b = a and b$, and $b^a = (a => b)$ satisfies $(c and a <= b) <==> (c <= (a => b))$.
  + The category $op("Cat")$ of small categories is a CCC, with $1$ the one-object discrete category, $cal(A) times cal(B)$ the product category, and $cal(B)^cal(A) = [cal(A), cal(B)]$ the functor category.
  + By contrast, $op("Top")$ fails to be Cartesian closed (compact-open topology is not right adjoint to $(-) times X$ for non-locally-compact $X$), whereas both compactly generated spaces and $op("Cond")(op("Set"))$ (#note-ref(<p5-note-condensed>, [Part V Extended Note 5])) are Cartesian closed.
] <p3-lcl-ex-ccc>

In @ch07 we saw the Curry--Howard correspondence linking intuitionistic natural deduction to the simply typed $lambda$-calculus. Lambek observed that Cartesian closed categories provide the exact third vertex of this triangle.

#theorem("The Curry\u{2013}Howard\u{2013}Lambek correspondence")[
  The fragment with $top$, $and$, and $->$ of intuitionistic natural deduction corresponds to the typed $lambda$-calculus with unit, products, and functions. The correspondence identifies proofs and terms modulo the corresponding computation and uniqueness equations (the $beta$- and $eta$-laws), not just reduction to $beta$-normal form.

  The syntax of this pure fragment presents the free Cartesian closed category on its atomic types. More generally, typed equational $lambda$-theories with these type formers and small Cartesian closed categories give equivalent presentations. A context $Gamma = (x_1 : A_1, dots, x_n : A_n)$ denotes a product; a term $Gamma tack.r t : B$ denotes a map from that product to $B$. Abstraction is currying, and application uses evaluation $op("ev")$. The $beta$- and $eta$-equations for function types are the adjunction equations:
    $
      op("ev") compose (op("curry")(g) times "id"_A) = g quad (beta), quad op("curry")(op("ev") compose (h times "id"_A)) = h quad (eta).
    $
] <p3-lcl-thm-lambek>

#reference-note[
  For the full bicategorical equivalence between typed $lambda$-theories and small Cartesian closed categories, see J. Lambek and P. J. Scott, *Introduction to Higher-Order Categorical Logic* (1986), Part I, #("\u{00A7}")#("\u{00A7}")1--11. Extending from simple types to dependent $Pi$- and $Sigma$-types (Extended Note 1) replaces CCCs by *locally Cartesian closed categories* (or split comprehension categories / categories with families), where pullback along $Gamma dot A -> Gamma$ has both a left adjoint ($Sigma$) and a right adjoint ($Pi$).
]

== Lawvere's Fixed-Point Theorem <p3-lcl-sec-lawvere>

In any category with a terminal object $1$, a *global element* (or *point*) of an object $X$ is a morphism $x : 1 -> X$. Given a morphism $phi : A times A -> B$, its curried form $op("curry")(phi) : A -> B^A$ assigns to each point $a : 1 -> A$ the morphism $phi_a : A -> B$ obtained by fixing the first coordinate to $a$.

#definition("Point-surjective morphism")[
  In a category $cal(C)$ with terminal object $1$ and binary products, a morphism $phi : A times A -> B$ (equivalently its transpose $e = op("curry")(phi) : A -> B^A$ in a CCC) is *weakly point-surjective* if every morphism $g : A -> B$ is represented by some global element $a : 1 -> A$, in the sense that
  $
    forall g : A -> B, quad exists a : 1 -> A, quad forall x : 1 -> A, quad g compose x = phi compose lr(chevron.l a, x chevron.r).
  $
  When $cal(C)$ is a CCC, saying $e : A -> B^A$ is *point-surjective* (every $1 -> B^A$ factors as $e compose a$ for some $a : 1 -> A$) automatically implies weak point-surjectivity of $phi = op("ev") compose (e times "id"_A)$: indeed, $op("curry")(g) : 1 -> B^A$ factors as $e compose a$, and uncurrying gives $g = phi compose lr(chevron.l a compose !_A, "id"_A chevron.r)$.
] <p3-lcl-def-point-surjective>

#theorem("Lawvere's fixed-point theorem")[
  Let $cal(C)$ be a category with terminal object $1$ and binary products (in particular, any Cartesian closed category). If there exists a weakly point-surjective morphism $phi : A times A -> B$ (for instance, a point-surjective morphism $e : A -> B^A$ in a CCC), then *every* endomorphism $f : B -> B$ has a fixed point: there exists a global element $b : 1 -> B$ such that
  $
    f compose b = b.
  $
] <p3-lcl-thm-lawvere>

#proof[
  Let $Delta_A = lr(chevron.l "id"_A, "id"_A chevron.r) : A -> A times A$ be the diagonal morphism, and form the composite
  $
    g := f compose phi compose Delta_A : A -> B.
  $
  By weak point-surjectivity of $phi$, there exists a global element $a : 1 -> A$ representing $g$, meaning $g compose x = phi compose lr(chevron.l a, x chevron.r)$ for every $x : 1 -> A$. Define $b := phi compose lr(chevron.l a, a chevron.r) : 1 -> B$. Evaluating the representation identity at $x = a$ yields
  $
    b = phi compose lr(chevron.l a, a chevron.r) = g compose a = f compose phi compose Delta_A compose a = f compose phi compose lr(chevron.l a, a chevron.r) = f compose b.
  $
  Hence $b$ is a fixed point of $f$.
] <p3-lcl-proof-lawvere>

The theorem has two equally powerful readings:
- *Contrapositive (no-go / diagonalization):* if $B$ admits a fixed-point-free endomorphism $f : B -> B$ (such as Boolean negation $not$), then *no* morphism $A -> B^A$ can be point-surjective.
- *Positive (fixed-point combinators):* if $A -> B^A$ *is* point-surjective, then the proof explicitly constructs a fixed point for *every* endomorphism of $B$.

== Four Classical Diagonal Arguments as Corollaries <p3-lcl-sec-corollaries>

#corollary("Cantor's theorem and Russell's paradox")[
  In $cal(C) = op("Set")$, take $B = {0, 1}$ and the negation map $not : B -> B$ ($0 |-> 1$, $1 |-> 0$), which has no fixed point. By @p3-lcl-thm-lawvere, for every set $A$ there is no surjection $e : A -> {0, 1}^A tilde.equiv cal(P)(A)$. In particular, no universal set $V$ can contain its own power set via a surjection $V -> cal(P)(V)$ (Russell's paradox).
] <p3-lcl-cor-cantor>

#proof[
  In $op("Set")$, a map $e : A -> B^A$ is surjective iff it is point-surjective (since global elements $1 -> X$ are elements of $X$). Because $not(0) = 1 != 0$ and $not(1) = 0 != 1$, $not$ has no fixed point; the contrapositive of @p3-lcl-thm-lawvere immediately rules out any surjection $A -> B^A$.
] <p3-lcl-proof-cantor>

#corollary("G\u{00F6}del's diagonal lemma, Tarski's theorem, and the halting problem")[
  + *(G#("\u{00F6}")del's diagonal lemma)* For any arithmetical formula $B(x)$, the syntactic diagonal operation $d(n)$ computes the code of the result of substituting $overline(n)$ into the one-variable formula coded by $n$. Represent $d$ in Q by $D(x,y)$, and let $k$ be the code of $C(x) := exists y, (D(x,y) and B(y))$. The sentence $sigma := C(overline(k))$ has code $d(k)$, and Q proves $sigma <-> B(overline(d(k)))$ (@ch06-lem-diagonal). This is a syntactic instance of the diagonal pattern, not a fixed-point theorem for arbitrary maps of sentence equivalence classes: negation is such a map and has no fixed point modulo a consistent classical theory.
  + *(Tarski's undefinability of truth)* If truth in $NN$ were definable by $op("Tr")(x)$, the Boolean relation $phi(m,n)$ given by $op("Tr")$ of the code of $psi_m(overline(n))$ would be arithmetically definable. Use $0$ for an invalid formula code. The rows of $phi$ would represent every arithmetically definable Boolean map on $NN$, but the definable diagonal $g(n)=1-phi(n,n)$ cannot be one of those rows. This is Lawvere's argument for definable maps.
  + *(Unsolvability of the halting problem)* A total computable halting decider $H(m,n)$ would have a row for every total computable Boolean function $g$: take a program $m$ that halts on $n$ exactly if $g(n)=1$. Lawvere's argument now applies to computable maps: the total computable diagonal $n |-> 1-H(n,n)$ cannot occur as a row.
] <p3-lcl-cor-diagonal-incompleteness>

#corollary("The Y-combinator in the untyped lambda calculus")[
  In a Cartesian closed category, suppose an object $D$ is *reflexive*, meaning there exists a retraction $e : D -> D^D$ with right inverse $s : D^D -> D$ ($e compose s = "id"_(D^D)$)---the categorical semantics of Scott's $D_infinity$ models of the untyped $lambda$-calculus (@ch07). Then $e$ is automatically point-surjective (every $h : 1 -> D^D$ factors as $e compose (s compose h)$). Applying the proof of @p3-lcl-thm-lawvere to any $f : D -> D$ sets $g(x) = f(e(x)(x))$, picks $a = s(op("curry")(g))$, and produces the fixed point
  $
    b = e(a)(a) = (lambda x. f(x x))(lambda x. f(x x)) = Y f,
  $
  recovering Curry's fixed-point combinator $Y = lambda f. (lambda x. f(x x))(lambda x. f(x x))$ directly from Lawvere's proof!
] <p3-lcl-cor-y-combinator>

#data-table(
  (
    ([Cantor's theorem], [$op("Set")$], [$A$], [${0, 1}$], [Negation $not$ (no fixed point) $=>$ no surjection $A -> 2^A$]),
    ([G#("\u{00F6}")del diagonal lemma], [Arithmetic syntax], [$NN$ (codes)], [Sentence codes], [Represent $d(n)$ and instantiate the template at its own code]),
    ([Halting / Tarski], [Computable / definable maps], [$NN$], [${0, 1}$], [Negation $not$ $=>$ no total decider / truth predicate]),
    ([$Y$-combinator], [Reflexive object in a CCC], [$D$], [$D$], [Retraction $D -> D^D$ exists $=>$ every $f : D -> D$ has fixed point $Y f$]),
  ),
  columns: (1.05fr, 1.05fr, 0.75fr, 0.85fr, 1.8fr),
  header: ([Result], [Ambient category], [Object $A$], [Object $B$], [Endomorphism $f$ and conclusion]),
  size: 9pt,
  inset: 4.5pt,
)

#key-idea[
  *Separating diagonal reasoning from the coding work.* Lawvere's theorem uses only products, a terminal object, and the representation hypothesis. In the applications, substantive work lies in justifying that hypothesis, or in arithmetic in representing the diagonal substitution map directly.
] <p3-lcl-key-scope>

== Exercises <p3-lcl-sec-exercises>

#exercise("Lawvere's theorem for partial maps")[
  Modify @p3-lcl-thm-lawvere for $B = {0, 1, bot}$ (representing partial Boolean computations, with $bot$ denoting divergence). Explain why the map $f(0) = 1$, $f(1) = 0$, $f(bot) = bot$ *does* have a fixed point ($bot$), and how this reconciles the existence of a universal *partial* computable function $phi_u : NN times NN harpoon.rt {0, 1}$ with the nonexistence of a *total* halting decider.
] <p3-lcl-exer-partial>

#exercise("Deduce beta and eta from the adjunction")[
  In a Cartesian closed category $cal(C)$, derive the $beta$- and $eta$-equations of @p3-lcl-thm-lambek directly from the triangle identities of the adjunction $(-) times A tack.l (-)^A$ (#part-ref(<co2-def-adjunction>, [Part II Chapter 5])).
] <p3-lcl-exer-beta-eta>

#exercise("No nontrivial fixed-point-free endomorphism in a reflexive object")[
  Show that if $D$ is a reflexive object in a CCC ($D^D$ is a retract of $D$), then every morphism $f : D -> D$ has a fixed point, and deduce that no set $D$ with $|D| >= 2$ can be reflexive in $op("Set")$.
] <p3-lcl-exer-reflexive>

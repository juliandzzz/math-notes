#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 4 --- Limits and Colimits])

#solution(<co2-exer-set-limit>)[
  Write $X = {0, 1}$ and $Y = {0, 1, 2}$.

  _The product._ The product is the set of pairs
  $ X times Y = {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)} $
  with $pi_1 (x, y) = x$ and $pi_2 (x, y) = y$. For the test cone, $Q = {a, b}$,
  $f$ constant at $0$ and $g (a) = 1$, $g (b) = 2$, the unique mediator is
  $ h (a) = (0, 1), quad h (b) = (0, 2) $
  and indeed $pi_1 (h (a)) = 0 = f (a)$, $pi_2 (h (a)) = 1 = g (a)$, and
  similarly at $b$. Uniqueness is immediate: an element of $X times Y$ is
  determined by its two coordinates, so any $h'$ with the same composites has
  $h' (a) = (f (a), g (a)) = h (a)$ and $h' (b) = (f (b), g (b)) = h (b)$.

  _The equalizer._ Let $f, g : X -> X$ be $f (x) = x$ and $g (x) = 0$. Then
  $ E = {x in X | x = 0} = {0} $
  with inclusion $e : E -> X$. The condition $f compose e = g compose e$ holds
  because both sides send $0$ to $0$. A map $h : Q -> X$ with
  $f compose h = g compose h$ satisfies $h (q) = f (h (q)) = g (h (q)) = 0$ for
  every $q$, so $h$ factors through ${0}$: the factorization
  $k : Q -> E$ is $k (q) = 0$, and it is unique because $E$ is a singleton.
]

#solution(<co2-exer-pullback-set>)[
  Let $f : {0, 1, 2} -> {0, 1}$ be $f (0) = f (1) = 1$, $f (2) = 0$, and let
  $g : {a, b} -> {0, 1}$ be $g (a) = 1$, $g (b) = 0$. The pullback is the set of
  pairs on which the two values agree:
  $ P = {(x, y) in {0, 1, 2} times {a, b} | f (x) = g (y)} = {(0, a), (1, a), (2, b)} $
  with $p_1 (x, y) = x$ and $p_2 (x, y) = y$. The condition
  $f compose p_1 = g compose p_2$ holds by construction of $P$: both sides send
  $(x, y)$ to the common value $f (x) = g (y)$.

  For the universal property take $Q = {ast.op}$ and the cone with $h$ and $k$
  given by $h (ast.op) = 0$, $k (ast.op) = a$; this is a cone because
  $f (0) = 1 = g (a)$. The mediator must satisfy
  $p_1 (u (ast.op)) = 0$ and $p_2 (u (ast.op)) = a$, and the only element of
  $P$ with first coordinate $0$ and second coordinate $a$ is $(0, a)$, so
  $u (ast.op) = (0, a)$ is the unique solution. (A cone with $h (ast.op) = 2$
  and $k (ast.op) = b$ gives the mediator $(2, b)$ in the same way; a cone
  mixing unequal values, such as $h (ast.op) = 0$ and $k (ast.op) = b$, is
  not a cone at all, since $f (0) = 1 != 0 = g (b)$.)
]

#solution(<co2-exer-product-terminal>)[
  Let $1$ be a terminal object of $C$, with unique maps $!_X : X -> 1$ and $!_Y : Y -> 1$.

  _A product gives a pullback._ Suppose $(X times Y, pi_1, pi_2)$ is a product of
  $X$ and $Y$. The square with legs $pi_1, pi_2$ over the cospan
  $X -> 1 <- Y$ commutes: both composites $!_X compose pi_1$ and
  $!_Y compose pi_2$ are morphisms $X times Y -> 1$, and there is only one such
  morphism because $1$ is terminal. Now let $Q$ be an object with $h : Q -> X$
  and $k : Q -> Y$ satisfying $!_X compose h = !_Y compose k$ (a condition that
  holds automatically, again by terminality of $1$). The product property gives
  $lr(chevron.l  h, k  chevron.r) : Q -> X times Y$ with
  $pi_1 compose lr(chevron.l  h, k  chevron.r) = h$ and
  $pi_2 compose lr(chevron.l  h, k  chevron.r) = k$; any $u$ with these two composites
  equal to $h$ and $k$ is equal to $lr(chevron.l  h, k  chevron.r)$ by the uniqueness
  part of the product property. So the product is a pullback.

  _A pullback gives a product._ Conversely, suppose $(P, p_1, p_2)$ is a
  pullback of $X -> 1 <- Y$. Given $Q$ with $h : Q -> X$ and $k : Q -> Y$, the
  compatibility condition $!_X compose h = !_Y compose k$ is automatic, so the
  pullback property produces $u : Q -> P$ with $p_1 compose u = h$ and
  $p_2 compose u = k$, and it is unique. Hence $(P, p_1, p_2)$ satisfies the
  elementwise product condition. The two universal properties therefore encode
  the same data, as claimed.
]
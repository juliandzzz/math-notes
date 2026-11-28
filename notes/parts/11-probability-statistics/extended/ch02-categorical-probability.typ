#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Giry Monad and Markov Categories: Categorical Probability <p11-note-cat-prob>

In #ref(<ps-u1-unit>)--@ps-u3-unit, probability theory is built on measurable functions $X : Omega -> E$, conditional expectations $EE[Y | cal(G)]$, Markov transition kernels $P(x, B)$, and sufficient statistics $T(X)$. At first glance these look like separate measure-theoretic gadgets. A categorical shift---replacing deterministic measurable maps by *Markov kernels* as the basic morphisms---reveals that all of them belong to one algebraic architecture: the *Kleisli category of the Giry monad* (using #part-ref(<extD-monads>, [Part II Extended Note 4])) and its abstract axiomatization, *Markov categories* (Fritz, 2020).

== Markov Kernels and Chapman--Kolmogorov Composition <p11-cpr-sec-kernels>

#definition("Markov kernel and deterministic kernels")[
  Let $(X, cal(F)_X)$ and $(Y, cal(F)_Y)$ be measurable spaces. A *Markov kernel* (or *probability kernel*) $kappa : X arrow.r.squiggly Y$ is a function $kappa : X times cal(F)_Y -> [0, 1]$ such that:
  + for every $x in X$, $B |-> kappa(x, B)$ is a probability measure on $(Y, cal(F)_Y)$;
  + for every measurable set $B in cal(F)_Y$, $x |-> kappa(x, B)$ is $cal(F)_X$-measurable.
  Every measurable map $f : X -> Y$ defines a *deterministic kernel* $delta_f : X arrow.r.squiggly Y$ by $delta_f (x, B) := bold(1)_B (f(x))$ (the Dirac measure at $f(x)$). A probability measure $mu$ on $Y$ is equivalently a Markov kernel $1 arrow.r.squiggly Y$ from the one-point measurable space $1 = {*}$.
] <p11-cpr-def-kernel>

#definition("Kleisli (Chapman\u{2013}Kolmogorov) composition of Markov kernels")[
  Given Markov kernels $kappa : X arrow.r.squiggly Y$ and $eta : Y arrow.r.squiggly Z$, their *composite* $eta compose_K kappa : X arrow.r.squiggly Z$ is defined for $x in X$ and $C in cal(F)_Z$ by
  $
    (eta compose_K kappa)(x, C) := integral_Y eta(y, C) kappa(x, dif y).
  $
] <p11-cpr-def-comp>

#theorem("Category of Markov kernels")[
  Measurable spaces together with Markov kernels as morphisms, composition $compose_K$, and identity kernels $op("id")_X := delta_("id"_X)$ form a category $op("Stoch")$. Moreover, $f |-> delta_f$ defines a functor $op("Meas") -> op("Stoch")$ that is faithful on measurable spaces whose singletons are measurable.
] <p11-cpr-thm-markov-cat>

#proof[
  For each $x in X$, $C |-> integral_Y eta(y, C) kappa(x, dif y)$ is a probability measure by monotone convergence and $eta(y, Z) = 1$, $kappa(x, Y) = 1$. Measurability in $x$ holds for indicator functions $eta(y, C)$ by monotone-class / simple-function approximation of $y |-> eta(y, C)$ and measurability of $x |-> kappa(x, B)$. Left and right unit laws are immediate: $integral_Y delta_("id")(y, C) kappa(x, dif y) = integral_Y bold(1)_C (y) kappa(x, dif y) = kappa(x, C)$ and $integral_X eta(y, C) delta_("id")(x, dif y) = eta(x, C)$. Associativity $((zeta compose_K eta) compose_K kappa)(x, D) = (zeta compose_K (eta compose_K kappa))(x, D)$ follows from integrating a bounded measurable function $h(z) = zeta(z, D)$ against $eta compose_K kappa$: by simple-function approximation and monotone convergence, $integral_Z h(z) (eta compose_K kappa)(x, dif z) = integral_Y (integral_Z h(z) eta(y, dif z)) kappa(x, dif y)$. Finally, $delta_g compose_K delta_f = delta_(g compose f)$ is immediate from evaluating Dirac integrals.
] <p11-cpr-proof-markov-cat>

#proposition("Pushforwards and Chapman\u{2013}Kolmogorov as categorical composition")[
  + If $mu : 1 arrow.r.squiggly X$ is a probability distribution and $kappa : X arrow.r.squiggly Y$ is a Markov kernel, then $kappa compose_K mu : 1 arrow.r.squiggly Y$ is the marginal distribution $(kappa compose_K mu)(B) = integral_X kappa(x, B) mu(dif x)$; when $kappa = delta_f$, this is the pushforward measure $f_* mu$.
  + A time-homogeneous discrete-time Markov chain (@ps-u2-unit) with one-step transition kernel $P : E arrow.r.squiggly E$ has $n$-step kernel $P^n = P compose_K dots compose_K P$; the *Chapman--Kolmogorov equations* $P^(m+n) = P^n compose_K P^m$ are simply associativity of composition in $op("Stoch")$!
] <p11-cpr-prop-chapman-kolmogorov>

== The Giry Monad <p11-cpr-sec-giry>

Why does $compose_K$ look like monadic Kleisli composition? Because $op("Stoch")$ *is* the Kleisli category of a monad on $op("Meas")$ (#part-ref(<extD-monads>, [Part II Extended Note 4])).

#definition("The Giry functor, unit, and multiplication")[
  For any measurable space $(X, cal(F)_X)$, let $cal(G)(X)$ be the set of probability measures on $(X, cal(F)_X)$, equipped with the coarsest $sigma$-algebra making every evaluation map $op("ev")_A : cal(G)(X) -> [0, 1]$, $mu |-> mu(A)$ ($A in cal(F)_X$) measurable.
  + On measurable maps $f : X -> Y$, $cal(G)(f)(mu) := f_* mu$ (pushforward measure).
  + The *unit* $eta_X : X -> cal(G)(X)$ sends $x |-> delta_x$ (Dirac mass).
  + The *multiplication* $mu_X : cal(G)(cal(G)(X)) -> cal(G)(X)$ averages a measure over measures: $mu_X (P)(A) := integral_(cal(G)(X)) nu(A) P(dif nu)$.
] <p11-cpr-def-giry>

#theorem("The Giry monad and its Kleisli category")[
  The triple $(cal(G), eta, mu)$ is a monad on $op("Meas")$. A measurable map $X -> cal(G)(Y)$ is *identically* a Markov kernel $kappa : X arrow.r.squiggly Y$, and the Kleisli category $op("Meas")_cal(G)$ coincides with $op("Stoch")$.
] <p11-cpr-thm-giry-monad>

== Markov Categories: Disintegration, Independence, and Sufficiency <p11-cpr-sec-markov>

The category $op("Stoch")$ carries extra symmetric monoidal structure: the *product kernel* $(kappa_1 times.o kappa_2)((x_1, x_2), B_1 times B_2) = kappa_1 (x_1, B_1) kappa_2 (x_2, B_2)$ (independent sampling), the deterministic *copy map* $op("copy")_X = delta_(x |-> (x, x)) : X arrow.r.squiggly X times.o X$, and the unique *discard map* $op("del")_X : X arrow.r.squiggly 1$. Abstracting these axioms produces *Markov categories*.

#definition("Markov category and deterministic morphisms")[
  A *Markov category* is a symmetric monoidal category $(cal(C), times.o, I)$ in which every object $X$ is equipped with a commutative comonoid structure $(op("copy")_X : X -> X times.o X, op("del")_X : X -> I)$ compatible with the monoidal product, such that the monoidal unit $I$ is terminal---equivalently, every morphism $f : X -> Y$ is *causal* ($op("del")_Y compose f = op("del")_X$, encoding that total probability is $1$). A morphism $f : X -> Y$ is *deterministic* if it commutes with copying:
  $
    op("copy")_Y compose f = (f times.o f) compose op("copy")_X.
  $
] <p11-cpr-def-markov-cat-axioms>

In $op("Stoch")$, a Markov kernel $kappa : X arrow.r.squiggly Y$ is deterministic in the sense of @p11-cpr-def-markov-cat-axioms iff $kappa(x, B) in {0, 1}$ for all $x, B$ (on standard Borel spaces, iff $kappa = delta_f$ for a measurable map $f$): intuitively, drawing twice independently from $kappa(x, -)$ agrees with drawing once and copying the outcome iff $kappa(x, -)$ has zero randomness!

#theorem("Disintegration and Bayes' rule in Stoch")[
  Let $X$ and $Y$ be standard Borel spaces (e.g., Polish spaces with their Borel $sigma$-algebras) and let $rho : 1 arrow.r.squiggly X times Y$ be a joint probability distribution with $X$-marginal $rho_X = (op("id")_X times.o op("del")_Y) compose_K rho$. Then there exists a *conditional Markov kernel* $kappa_(Y|X) : X arrow.r.squiggly Y$ (unique $rho_X$-a.s.) such that
  $
    rho = (op("id")_X times.o kappa_(Y|X)) compose_K op("copy")_X compose_K rho_X.
  $
  More generally, for standard Borel $Theta$ and $X$, given a prior $pi : 1 arrow.r.squiggly Theta$ and a statistical likelihood kernel $p : Theta arrow.r.squiggly X$, forming the joint distribution $(op("id")_Theta times.o p) compose_K op("copy")_Theta compose_K pi$ and disintegrating with respect to $X$ produces the *Bayesian posterior kernel* $p_(Theta|X) : X arrow.r.squiggly Theta$.
] <p11-cpr-thm-disintegration>

#proposition("Categorical sufficiency (Fisher\u{2013}Neyman)")[
  Let $X$ and $Y$ be standard Borel and let $p : Theta arrow.r.squiggly X$ be a statistical model (a Markov kernel from parameters $Theta$ to observations $X$) and let $T : X -> Y$ be a deterministic measurable statistic (@ps-u3-unit). Then $T$ is *sufficient* for $p$ iff there exists a parameter-independent Markov kernel $q : Y arrow.r.squiggly X$ such that the following *sufficiency factorization* holds in $op("Stoch")$:
  $
     p = q compose_K (delta_T compose_K p) quad "and" quad delta_T compose_K q = op("id")_Y quad (T_* p_theta "-a.s. for each" theta).
  $
   Equivalently, $q$ is one version of the conditional distribution of $X$ given $T(X)$ that works for every parameter. To obtain it from eventwise sufficiency (@ps-u3-def-sufficient), choose common versions for a countable determining class of Borel sets of $X$. Evaluation on this class is a Borel injection of the standard Borel space of probability laws on $X$ into a countable product of intervals, with Borel image and measurable inverse. Invert the vector of versions on that image and choose an arbitrary fixed law elsewhere. For each parameter separately, the selected vector agrees almost surely with the evaluations of its regular conditional law, by countability. Thus the resulting kernel disintegrates every $p_theta$; its pushforward by $T$ equals the identity kernel almost surely for each $T_* p_theta$. Conversely, the two displayed identities yield the common conditional law by restricting the mixture to $T^(-1)(B)$ for each measurable $B subset.eq Y$.
] <p11-cpr-prop-sufficiency>

#data-table(
  (
    ([Probability measure $mu$ on $X$], [State / morphism $mu : 1 arrow.r.squiggly X$]),
    ([Deterministic measurable map $f : X -> Y$], [Copy-preserving morphism $delta_f : X arrow.r.squiggly Y$]),
    ([Marginalization / pushforward], [Composing with $op("del")$ / $delta_f$]),
    ([Independence $X perp Y$], [Joint state factors as product $mu_X times.o mu_Y$]),
    ([Chapman--Kolmogorov equations], [Associativity of composition $compose_K$]),
    ([Conditional distribution & Bayes' rule], [Disintegration factorization (@p11-cpr-thm-disintegration)]),
    ([Sufficient statistic $T(X)$], [Parameter-free kernel factorization $p = q compose_K (delta_T compose_K p)$]),
  ),
  columns: (1.55fr, 2.25fr),
  header: ([Classical probability / statistics (#ref(<ps-u1-unit>)--@ps-u3-unit)], [Markov-category translation ($op("Stoch")$)]),
  size: 9pt,
  inset: 4.5pt,
)

#key-idea[
  *Where category theory stops in probability.* Markov categories cleanly organize conditional independence, Bayes' rule, sufficiency, Blackwell--Sherman--Stein comparison of experiments, and, when suitable countable products and independence are available, formulations of zero-one laws such as Hewitt--Savage and Kolmogorov. Quantitative limit theorems---such as the Central Limit Theorem, Berry--Esseen bounds, It#("\u{00F4}")'s isometry, and Cram#("\u{00E9}")r's large deviations (Extended Note 1)---depend on real-valued variance, convexity, and martingale inequalities that live outside pure Markov-category axioms.
] <p11-cpr-key-scope>

#reference-note[
  See M. Giry, "A categorical approach to probability theory" (1982), and T. Fritz, "A synthetic approach to Markov kernels, conditional independence and theorems on sufficient statistics," *Adv. Math.* 370 (2020). The Lean 4 companion module `ProbabilityStatistics.CategoricalProbability` formalizes #ref(<p11-cpr-def-kernel>)--@p11-cpr-thm-disintegration directly against `Mathlib.Probability.Kernel`.
]

== Exercises <p11-cpr-sec-exercises>

#exercise("Zero-one characterization of deterministic kernels")[
  Show directly from @p11-cpr-def-markov-cat-axioms that a Markov kernel $kappa : X arrow.r.squiggly Y$ satisfies $op("copy")_Y compose_K kappa = (kappa times.o kappa) compose_K op("copy")_X$ iff $kappa(x, B)^2 = kappa(x, B)$ (hence $kappa(x, B) in {0, 1}$) for every $x in X$ and $B in cal(F)_Y$.
] <p11-cpr-exer-det>

#exercise("Conditional independence as a commuting diagram")[
  Express conditional independence $Y perp Z | X$ for a joint distribution $rho : 1 arrow.r.squiggly X times Y times Z$ as the factorization $rho = (op("id")_X times.o kappa_(Y|X) times.o kappa_(Z|X)) compose_K op("copy")_X^((3)) compose_K rho_X$ in $op("Stoch")$, and check that it agrees with the classical definition on finite spaces.
] <p11-cpr-exer-cond-indep>

#exercise("Finite-state sufficiency for Bernoulli trials")[
  For $n$ i.i.d. $op("Bernoulli")(theta)$ trials $X = (X_1, dots, X_n) in {0, 1}^n$ and $T(X) = sum_(i=1)^n X_i$, write down explicitly the parameter-independent Markov kernel $q : {0, 1, dots, n} arrow.r.squiggly {0, 1}^n$ realizing the sufficiency factorization of @p11-cpr-prop-sufficiency.
] <p11-cpr-exer-bernoulli>

#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Algorithmic Game Theory and Total Search (TFNP / PPAD) <p16-note-agt-ppad>

Classical optimization (Part XIV) assumes a single central planner minimizing a global objective. In decentralized networks, auctions, and markets, independent strategic agents optimize their *own* objectives, settling into *equilibria* rather than social optima. Algorithmic game theory asks three fundamental TCS questions: (1) how much social welfare is lost to selfishness (*Price of Anarchy*)? (2) how hard is it to *compute* an equilibrium that mathematics guarantees must exist (*$"TFNP"$* and *$"PPAD"$*)? and (3) how do we design incentives (*mechanisms*) so selfish agents act truthfully?

== Nash Equilibria, Potential Games, and Price of Anarchy <p16-ag-sec-poa>

#definition("Normal-form game, Nash equilibrium, and Price of Anarchy")[
  A finite *$k$-player game* consists of nonempty finite strategy sets $S_1, dots, S_k$ and cost functions $c_i : S_1 times dots times S_k -> RR$ (or payoffs $u_i = -c_i$). A strategy profile $s = (s_1, dots, s_k)$ is a *pure Nash equilibrium* (PNE) if no player can strictly reduce cost by deviating unilaterally: $c_i(s_i, s_(-i)) <= c_i(s'_i, s_(-i))$ for all $i$ and $s'_i in S_i$. Extending $c_i$ multilinearily to product probability distributions $sigma = (sigma_1, dots, sigma_k) in Delta(S_1) times dots times Delta(S_k)$ defines a *mixed Nash equilibrium* (MNE), whose existence in every finite game is guaranteed by Brouwer's fixed-point theorem (#part-ref(<co3-thm-brouwer>, [Part V]) / Kakutani).
  Given a social cost $C(s) := sum_(i=1)^k c_i(s)$, assume the optimal social cost $"OPT" := min_s C(s)$ is positive. The *Price of Anarchy* is $"PoA" := max_(s in "NE") C(s) / "OPT"$, where the choice of pure or mixed equilibria is specified, and costs are averaged over a mixed profile in the latter case. For pure PoA the equilibrium set must be nonempty.
] <p16-ag-def-nash>

#proposition("Rosenthal's potential function for congestion games")[
  In a *congestion game* with resource set $E$, each player $i$ chooses a subset $s_i subset.eq E$, each resource $e in E$ has a load-dependent delay $d_e(n_e)$ (where $n_e(s) := |{ i | e in s_i }|$), and $c_i(s) := sum_(e in s_i) d_e(n_e(s))$. Then the *Rosenthal potential*
  $
    Phi(s) := sum_(e in E) sum_(j = 1)^(n_e(s)) d_e(j)
  $
  is an *exact potential*: whenever player $i$ changes from $s_i$ to $s'_i$, $Phi(s'_i, s_(-i)) - Phi(s_i, s_(-i)) = c_i(s'_i, s_(-i)) - c_i(s_i, s_(-i))$. Consequently, every finite congestion game possesses at least one pure Nash equilibrium (any global minimizer of $Phi$).
] <p16-ag-prop-rosenthal>

#proof[
  When player $i$ switches from $s_i$ to $s'_i$, for every $e in s_i without s'_i$ the load drops from $n_e(s)$ to $n_e(s) - 1$, reducing $Phi$ by $d_e(n_e(s))$; for every $e in s'_i without s_i$ the load rises from $n_e(s)$ to $n_e(s) + 1$, increasing $Phi$ by $d_e(n_e(s) + 1) = d_e(n_e(s'_i, s_(-i)))$; and all other resources are unchanged. Summing over $e in E$ yields $Phi(s'_i, s_(-i)) - Phi(s) = c_i(s'_i, s_(-i)) - c_i(s)$. Since the strategy space is finite, $Phi$ attains a global minimum, which admits no strictly improving unilateral deviation.
]

Even when pure equilibria exist (as in network routing), selfishness can degrade traffic latency---as in Braess's paradox, where adding a zero-cost shortcut worsens every driver's delay! Roughgarden and Tardos proved a tight $4 / 3$ bound for nonatomic selfish routing with affine latencies (and $5 / 2$ for atomic routing via the same smoothness method).

#theorem("Roughgarden\u{2013}Tardos 4/3 Price of Anarchy for affine routing")[
  In a *nonatomic* selfish routing network where every edge $e in E$ has an affine nonnegative delay function $d_e(x) = a_e x + b_e$ ($a_e, b_e >= 0$), every Wardrop/Nash flow $f$ and every flow $f^*$ feasible for the same origin--destination demands satisfy
  $
    C(f) := sum_(e in E) f_e d_e(f_e) <= frac(4, 3) sum_(e in E) f_e^* d_e(f_e^*) = frac(4, 3) C(f^*).
  $
] <p16-ag-thm-poa>

#proof[
  Because $f$ is a Wardrop equilibrium, no unit of flow can reduce its path latency by switching to a path used by $f^*$, which yields the variational inequality $sum_(e in E) f_e d_e(f_e) <= sum_(e in E) f_e^* d_e(f_e)$. Now observe the elementary scalar inequality: for all $a, b, x, y >= 0$,
  $
    y (a x + b) <= y (a y + b) + frac(1, 4) x (a x + b),
  $
  since $a (x y - y^2 - x^2 / 4) - b x / 4 = - a (y - x / 2)^2 - b x / 4 <= 0$! Applying this edge by edge with $x = f_e, y = f_e^*$ gives
  $
    C(f) = sum_e f_e d_e(f_e) <= sum_e f_e^* d_e(f_e) <= sum_e f_e^* d_e(f_e^*) + frac(1, 4) sum_e f_e d_e(f_e) = C(f^*) + frac(1, 4) C(f).
  $
  Subtracting $(1 / 4) C(f)$ from both sides gives $(3 / 4) C(f) <= C(f^*)$, i.e., $C(f) <= (4 / 3) C(f^*)$.
]

== Total Search Problems: TFNP, PLS, and PPAD <p16-ag-sec-ppad>

The equilibrium existence question is trivial for finite games, but computing an equilibrium is a search problem. For rational bimatrix games an exact equilibrium admits a polynomial-length rational encoding and can be checked efficiently; the resulting total search problem cannot be $"NP"$-hard under solution-preserving reductions unless $"NP" = "coNP"$. Totality alone is not a claim about the encoding of exact equilibria in games with more players.

#definition("TFNP, PLS, and PPAD")[
  A relation $R subset.eq {0, 1}^* times {0, 1}^*$ belongs to *$"TFNP"$* (Total Function $"NP"$) if $R$ is polynomial-time checkable, polynomially balanced ($|y| <= "poly"(|x|)$), and *total*: for every $x$, there exists $y$ with $(x, y) in R$. Key subclasses are characterized by canonical complete problems:
  + *$"PLS"$* (Polynomial Local Search): find a local minimum when feasible solutions and their costs have polynomial-length encodings, and polynomial-time routines produce an initial feasible solution, evaluate the cost, and find a better neighbor or certify local optimality. For explicitly represented congestion games with rational delays, unilateral improvement and @p16-ag-prop-rosenthal give such a formulation.
  + *$"PPAD"$* (Polynomial Parity Arguments on Directed graphs): given circuits $S, P : {0, 1}^n -> {0, 1}^n$, put an edge $u -> v$ for $u != v$ exactly when $S(u) = v$ and $P(v) = u$. Given that $0^n$ is a known source (in-degree $0$, out-degree $1$), find *any other* vertex of degree $1$ (another source or a sink; problem *End-of-the-Line*). The finite directed path starting at $0^n$ must end at a sink. If the circuits fail the source condition, a failed check at $0^n$ can instead be returned, making the task total on circuit inputs.
] <p16-ag-def-ppad>

By a landmark theorem of Daskalakis, Goldberg, and Papadimitriou (2006) and Chen--Deng--Teng (2009), *computing an exact mixed Nash equilibrium of a rational $2$-player (bimatrix) game is $"PPAD"$-complete*---proved by reducing End-of-the-Line to discrete Sperner's Lemma / Brouwer fixed points and encoding arithmetic/comparison gates into graphical games! Thus Nash equilibria are universally guaranteed to exist, yet finding one is widely conjectured to be intractable in the worst case.

== Mechanism Design and the VCG Mechanism <p16-ag-sec-vcg>

In *mechanism design* (reverse game theory), players have private valuations $v_i : Omega -> RR$ over outcomes $omega in Omega$ and report bids $b_i$; a mechanism selects an outcome $omega(b) in Omega$ and charges payments $p_i(b) in RR$, giving quasilinear utility $u_i(b) = v_i(omega(b)) - p_i(b)$. A mechanism is *dominant-strategy incentive compatible* (DSIC / truthful) if reporting $b_i = v_i$ maximizes $u_i$ regardless of other players' bids.

#theorem("Vickrey\u{2013}Clarke\u{2013}Groves (VCG) mechanism")[
  For a nonempty finite outcome space $Omega$ and reported valuations $b = (b_1, dots, b_k)$, define the social-welfare-maximizing outcome $omega^*(b) := arg max_(omega in Omega) sum_(j=1)^k b_j(omega)$ and Clarke pivot payments
  $
    p_i(b) := max_(omega in Omega) sum_(j != i) b_j(omega) - sum_(j != i) b_j(omega^*(b)).
  $
  Then the VCG mechanism $(omega^*, p)$ is DSIC (truthful), maximizes social welfare at truth, and charges every player the exact *externality* they impose on all other players ($p_i >= 0$). For a single-item auction with nonnegative bids and at least two bidders, VCG specializes to the *second-price (Vickrey) auction*.
] <p16-ag-thm-vcg>

#proof[
  Fix any bids $b_(-i)$ of the other players, and let $H_i(b_(-i)) := max_(omega in Omega) sum_(j != i) b_j(omega)$, which does *not* depend on player $i$'s bid $b_i$. Under bid $b_i$, player $i$'s utility is
  $
    u_i(b_i, b_(-i)) = v_i(omega^*(b_i, b_(-i))) - p_i(b_i, b_(-i)) = (v_i(omega^*) + sum_(j != i) b_j(omega^*)) - H_i(b_(-i)).
  $
  Because $H_i(b_(-i))$ is independent of $b_i$, player $i$ maximizes $u_i$ by inducing the outcome $omega^*$ that maximizes $v_i(omega) + sum_(j != i) b_j(omega)$---which is *precisely* the outcome $omega^*(v_i, b_(-i))$ chosen when player $i$ bids truthfully ($b_i = v_i$)! Finally, $p_i(b) >= 0$ directly from the definition of $max_omega sum_(j != i) b_j(omega)$.
]

#reference-note[
  Potential games, Roughgarden--Tardos Price of Anarchy, $"TFNP"$/$"PPAD"$ completeness of Nash, and VCG mechanism design follow Tim Roughgarden, *Twenty Lectures on Algorithmic Game Theory* [19, Lectures 3, 11--13, 19--20] and Nisan--Roughgarden--Tardos--Vazirani [20].
]

== Exercises <p16-ag-sec-exercises>

#exercise("Braess's paradox attains the 4/3 bound")[
  Consider a unit-demand network from $s$ to $t$ with two parallel paths $s -> u -> t$ and $s -> v -> t$, where edges $(s, u), (v, t)$ have delay $d(x) = x$ and edges $(u, t), (s, v)$ have constant delay $d(x) = 1$. Compute the Nash cost before and after adding a zero-delay directed shortcut $(u, v)$, showing that adding the edge worsens every driver's latency from $3 / 2$ to $2$ (ratio $4 / 3$, matching @p16-ag-thm-poa).
] <p16-ag-exer-braess>

#exercise("Second-price auction from VCG")[
  Verify directly from @p16-ag-thm-vcg that for a single indivisible item ($k >= 2$, $Omega = {1, dots, k}$, $v_i(omega) = v_i bold(1)_[omega = i]$, $v_i >= 0$), VCG allocates the item to the highest bidder and charges the second-highest bid.
] <p16-ag-exer-vickrey>

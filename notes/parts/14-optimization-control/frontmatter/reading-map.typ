#import "/notes/common/template.typ": part-opening

#part-opening([Reading Map])

Optimization problems here are analyzed through four linked mechanisms. Convex geometry provides supporting hyperplanes and normal cones, while calculus gives first- and second-order stationarity conditions. Duality turns constraints into lower bounds and optimality certificates, and dynamic programming composes stage decisions into global value functions. The first six chapters work in finite-dimensional real spaces unless an explicitly different model is stated. The final two chapters use deterministic continuous-time dynamics first, then add stochastic disturbances under stated measurability and integrability assumptions.

#heading(level: 3, numbering: none, outlined: false)[Route Through the Chapters]

1. *Convex geometry* defines convexity, epigraphs, and separation, then derives supporting inequalities and the geometry of minimizers.
2. *Optimality* distinguishes global, local, and stationary points; it derives first- and second-order tests and shows why nonconvex stationary points can mislead.
3. *Duality and KKT* derives Lagrangian lower bounds, complementary slackness, constraint qualifications, and the convex Slater theorem.
4. *Algorithms* connects curvature bounds to gradient, accelerated, proximal, Newton, and stochastic methods, with their assumptions and rates.
5. *Linear programming* identifies vertices of standard-form polyhedra with basic feasible solutions, proves weak duality, and reads complementary slackness geometrically.
6. *Integer and network models* studies relaxations, integrality gaps, branch-and-bound, cuts, flows, and total unimodularity.
7. *Dynamic programming* proves Bellman's recursion by splitting a feasible policy at its first action and introduces the HJB equation.
8. *Pontryagin and stochastic control* derives necessary conditions from variations, treats simple control constraints, and gives the stochastic HJB model.

The prerequisites are linear algebra, multivariable calculus, basic real analysis, probability, and elementary graph theory. Convex analysis is developed here rather than assumed. The dynamic-programming chapters assume familiarity with absolutely continuous state trajectories and It#("\u{00F4}")'s formula only where stochastic diffusion is introduced.

== Assumptions Are Part of Each Theorem

Each optimality test and convergence bound depends on specific hypotheses. Convexity differs from strict or strong convexity, differentiability differs from a Lipschitz-gradient bound, and primal feasibility differs from attainment. Likewise, KKT necessity (requiring a constraint qualification) differs from KKT sufficiency (requiring convexity), while Pontryagin's necessary condition differs from an HJB global verification test. Algorithmic rates are worst-case mathematical bounds for stated oracles and assumptions rather than empirical benchmarks, and stochastic or control results hold only under the unbiasedness, variance, filtration, admissibility, and endpoint hypotheses stated beside them.

== Source Use and Provenance

Course sources #link(<oc-ref-1>)[[1]]--#link(<oc-ref-9>)[[9]] and additional theorem references #link(<oc-ref-10>)[[10]]--#link(<oc-ref-11>)[[11]] are listed in #link(<oc-references>, [References and provenance]) (Part XIV), while `textbook/part14/SOURCES.md` records the exact inspected sections, access status, and license statements for [1]--[9]; no source exercise, prose, diagram, or PDF is reproduced here. Citations serve as further references rather than claims that every cited theorem is proved in these notes.

== Proof and Computation Conventions

Lean snippets formally verify only the encoded theorem in the named namespace, not the surrounding analytic development. Numerical arithmetic in worked examples is exact hand calculation unless labeled otherwise, and no solver output is used as evidence for any result.

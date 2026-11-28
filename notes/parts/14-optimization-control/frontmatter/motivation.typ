#import "/notes/common/template.typ": part-opening

#part-opening([Motivation])

Across economics, engineering, physics, statistics, and machine learning, problems take the form of choosing the best point, policy, or trajectory subject to constraints. Simply setting a derivative to zero fails at boundaries, misses global structure in nonconvex landscapes, ignores integrality constraints, and says nothing about how fast an iterative algorithm converges or how to prove that a candidate solution is truly optimal.

Part XIV unifies static optimization and dynamic control through geometry and duality. Convex sets, separation theorems, and KKT conditions turn primal minimization into dual lower bounds that certify optimality; first-order, proximal, Newton, linear-programming, and integer-network methods connect curvature and polyhedral geometry to explicit convergence guarantees; and dynamic programming, the Pontryagin maximum principle, and Hamilton--Jacobi--Bellman equations extend optimality to multi-stage, continuous-time, and stochastic trajectories.

#import "/notes/common/template.typ": part-opening

#part-opening([Notation and Sign Conventions])

Unless stated otherwise, vectors are in a finite-dimensional Euclidean space $RR^n$, the inner product is $x dot y = x^T y$, and $norm(x) = sqrt(x dot x)$. Inequalities between vectors are componentwise. The transpose of $A$ is $A^T$; $I$ is an identity matrix; $S_+^n$ is the cone of symmetric positive-semidefinite matrices.

For an extended-real-valued function $f$, its effective domain is $op("dom") f = {x | f(x) < infinity}$, and $op("argmin") f$ is the set of its minimizers (possibly empty). The gradient and Hessian are $nabla f$ and $nabla^2 f$. For a proper lower-semicontinuous convex function, $partial f(x)$ denotes its convex subdifferential. The indicator of a set $C$ is $delta_(C)(x)=0$ on $C$ and $+infinity$ otherwise.

A constrained minimization problem uses $g_(i)(x) <= 0$ and $h_(j)(x)=0$. Its Lagrange multipliers are $lambda_i >= 0$ and unrestricted $nu_j$; the Lagrangian is
$
  L(x,lambda,nu)=f(x)+sum_i lambda_i g_(i)(x)+sum_j nu_j h_(j)(x).
$
This sign convention is kept throughout. Linear programs are finite-dimensional; control states are $x(t)$ and controls are $u(t)$.

#import "/notes/common/template.typ": solution

== Chapter 8

*8.1.* Euler gives $1+h$ while $e^h=1+h+h^2/2+O(h^3)$. The one-step defect is $h^2/2+O(h^3)$, so the chapter's normalized local truncation error is $h/2+O(h^2)$, consistent with first-order convergence.

*8.2.* Stability requires $|1+h lambda|<=1$. For real $lambda<0$, this is $-2<=h lambda<=0$, or $0<h<=2/|lambda|$. At $lambda=-1000$, require $h<=0.002$; $h=0.003$ is outside the interval.

*8.3.* Consistency is the local approximation of the differential equation; the root condition is zero-stability, controlling accumulation of perturbations. A consistent multistep formula with a characteristic root outside the unit disk amplifies a parasitic solution, so it need not converge.

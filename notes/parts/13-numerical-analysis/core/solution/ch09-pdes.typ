#import "/notes/common/template.typ": solution

== Chapter 9

*9.1.* Substitute $u_j^n=e^(i j theta) g^n$; the second-difference symbol is $-4 sin^2(theta/2)$, so $g=1-4 mu sin^2(theta/2)$. Requiring $|g|<=1$ for every $theta$ gives $0<=mu<=1/2$. At $mu=3/4$ and $theta=pi$, $g=-2$.

*9.2.* Coercivity gives $alpha norm(e)_V^2<=a(e,e)$; Galerkin orthogonality rewrites $a(e,e)=a(e,u-v_h)$; boundedness gives the factor $M$. If $M=alpha$, the Galerkin solution attains the best-approximation error in the $V$-norm, since it is itself in $V_h$.

*9.3.* Measurement uncertainty ($3 times 10^(-3)$) is the largest listed term, followed by spatial error ($2 times 10^(-3)$). A rigorous total bound additionally needs every term to bound the same target error in compatible norms, a theorem linking each indicator to true error, and a justified triangle-inequality decomposition; an algebraic residual is not itself a solution-error bound without conditioning.

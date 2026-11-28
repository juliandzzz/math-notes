#import "/notes/common/template.typ": solution

#import "/notes/common/template.typ": solution, appendix-section

== Chapter 8 --- Pontryagin and HJB

#solution(<oc-u8-exer-pmp>)[
  $ H=(x^2+u^2)/2+lambda u. $
  The costate equation is $dot(lambda)=-x$; minimizing over unconstrained $u$ gives $u^*=-lambda$. The terminal state is free with terminal cost $phi(x)=x^2/2$, so $lambda(T)=phi'(x(T))=x(T)$.
]

#solution(<oc-u8-exer-pmp-hjb>)[
  From time $t$ to $T$, put $tau=T-t$. The constant optimal control for current state $x$ is $(r-x)/(1+tau)$, so
  $ V(t,x)=(x-r)^2/(2(1+T-t)), quad V_(x)(t,x)=(x-r)/(1+T-t). $
  Along the previously derived trajectory,
  $ x^*(t)-r=(x_0-r)(1+T-t)/(1+T), $
  hence $V_(x)(t,x^*(t))=(x_0-r)/(1+T)=lambda(t)$, exactly the constant PMP costate.
]
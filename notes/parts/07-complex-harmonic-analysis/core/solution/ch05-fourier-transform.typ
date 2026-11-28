#import "/notes/common/template.typ": solution

== Chapter 5 #("\u{00B7}") Fourier transform

#solution(<cha-ex-deriv>)[Integration by parts has no boundary term because $f$ is Schwartz:
$ hat(partial_j f)(xi)=integral partial_j f(x)e^(-2 pi i x dot xi)dif x
=2 pi i xi_j integral f(x)e^(-2 pi i x dot xi)dif x=2 pi i xi_j hat(f)(xi) . $
]

#solution(<cha-ex-gaussian-scale>)[Since $e^(-pi a|x|^2)=g(sqrt(a)x)$ for $g(x)=e^(-pi|x|^2)$, the dilation rule yields
$ cal(F)(e^(-pi a|x|^2))(xi)=a^(-n/2)e^(-pi|xi|^2/a) . $
]

#solution(<cha-ex-convolution-gaussian>)[The convolution theorem gives $hat(g*g)=hat(g)^2=e^(-2 pi xi^2)$. The Gaussian scaling formula gives
$ cal(F)(2^(-1/2)e^(-pi x^2/2))=e^(-2 pi xi^2) . $
Fourier inversion on Schwartz functions makes the two functions equal.]
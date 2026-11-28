#import "/notes/common/template.typ": solution

== Chapter 5

*5.1.* With $h=1/10$, the bound is $e h^2/12=e/1200 approx 2.27 times 10^(-3)$.

*5.2.* $D_h f(x)=((x+h)^3-x^3)/h=3x^2+3x h+h^2$, so its error from $3x^2$ is $3x h+h^2=O(h)$. The centered quotient is $((x+h)^3-(x-h)^3)/(2h)=3x^2+h^2$, with error $h^2=O(h^2)$.

*5.3.* The exact Simpson sum is $(0+4(1/8)+1)/6=1/4$. For $x^4$, the integral is $1/5$ and Simpson gives $(4/16+1)/6=5/24$, error $5/24-1/5=1/120$. Degree four is outside Simpson's guaranteed exactness class.

#import "/notes/common/template.typ": solution

== Chapter 3

*3.1.* Need $4/2^n<=10^(-6)$, i.e. $2^n>=4 times 10^6$. Since $2^21=2,097,152$ and $2^22=4,194,304$, take 22 bisections. The width is $4/2^22=1/1,048,576 approx 9.54 times 10^(-7)$; the midpoint's worst-case error is half that.

*3.2.* $f'(x)=m(x-alpha)^(m-1)$, so $x_+=x-(x-alpha)/m$ and $x_+ - alpha=((m-1)/m)(x-alpha)$. The absolute error contracts linearly by $(m-1)/m$ for $m>=2$.

*3.3.* For $x>0$, $abs(x-sqrt(2))=abs(x^2-2)/(x+sqrt(2))$. Near the negative root, the denominator $abs(x+sqrt(2))$ approaches zero in the corresponding factorization, so the residual does not distinguish which root is being estimated; use an interval or sign information.

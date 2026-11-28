#import "/notes/common/template.typ": solution

#solution(<cha-ex-multiplier-norm>)[The symbol is bounded by $1$, so Plancherel gives $norm(T_m f)_2<=norm(f)_2$. For the reverse bound choose an $L^2$ function whose Fourier transform is supported in $(0,infinity)$ and is nonzero, for example $hat(f)=1_([1,2])$. Then $T_m f=f$, so the operator norm is exactly $1$.]

#solution(<cha-ex-kernel>)[For nonzero $x$,
$ |K(x)|=|x_j||x|^(-n-1)<=|x|^(-n) . $
Differentiation gives
$ partial_l K(x)=delta_(j,l)|x|^(-n-1)-(n+1)x_j x_l|x|^(-n-3) , $
so $|partial_l K(x)|<=(n+2)|x|^(-n-1)$. If $abs(h)<=abs(x)/2$, every point on the segment from $x$ to $x-h$ has norm at least $abs(x)/2$; the mean value theorem therefore gives the required difference bound. On a sphere $x=r omega$, the angular factor is $omega_j$ and its average is zero by reflection symmetry.]

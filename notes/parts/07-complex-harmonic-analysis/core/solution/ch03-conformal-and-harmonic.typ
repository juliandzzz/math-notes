#import "/notes/common/template.typ": solution

== Chapter 3 #("\u{00B7}") Conformal and harmonic maps

#solution(<cha-ex-conjugate>)[The Cauchy--Riemann equations require $v_y=u_x=2x$ and $v_x=-u_y=2y$. Integrating gives $v=2 x y+C$.]

#solution(<cha-ex-log>)[For $z=x+i y !=0$, $u_x=x/(x^2+y^2)$ and $u_y=y/(x^2+y^2)$, so $Delta u=0$. If a single-valued harmonic conjugate $v$ existed, $u+i v$ would be holomorphic with derivative $u_x-i u_y=1/z$. It would make $1/z$ a derivative on the punctured plane, forcing its integral around the unit circle to be zero, contrary to
$
  integral_(|z|=1) (dif z)/z &= 2 pi i.
$
]

#solution(<cha-ex-disk-map>)[For $|z|<1$,
$ |1-overline(a)z|^2-|z-a|^2=(1-|a|^2)(1-|z|^2)>0 , $
so $|phi_a (z)|<1$. Solving $w=(z-a)/(1-overline(a)z)$ gives the inverse
$ z=(w+a)/(1+overline(a)w) , $
which maps the disk to itself by the same identity. Finally
$ phi'_a (z)=(1-|a|^2)/(1-overline(a)z)^2 !=0 $
throughout the disk.]
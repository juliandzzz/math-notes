#import "/notes/common/template.typ": solution

== Chapter 2 #("\u{00B7}") Cauchy and residues

#solution(<cha-ex-removable>)[The expansion $e^z-1=z+z^2/2!+z^3/3!+dots$ gives
$ (e^z-1)/z^2=1/z+1/2+z/3!+dots . $
Thus $0$ is a simple pole, not a removable singularity, and its residue is $1$.]

#solution(<cha-ex-residue>)[Partial fractions give
$ (z+1)/(z(z-1))=-1/z+2/(z-1) . $
Both poles $0$ and $1$ lie inside $|z|=3$ with residues $-1$ and $2$, so their sum is $1$ and the residue theorem gives $2 pi i$. Directly integrating the two partial fractions on $|z|=3$ gives $-2 pi i+4 pi i=2 pi i$.]

#solution(<cha-ex-rouche>)[On $|z|=2$, compare $z^5$ and $4z+1$. The perturbation satisfies $|4z+1|<=4|z|+1=9<32=|z^5|$ everywhere on the circle, so Rouch#("\u{00E9}")'s theorem gives $z^5+4z+1$ the same number of zeros inside $|z|<2$ as $z^5$, namely five counted with multiplicity.]
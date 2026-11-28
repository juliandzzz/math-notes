#import "/notes/common/template.typ": solution

#solution(<cha-noteC-ex-composition>)[In the Kohn--Nirenberg convention of these notes, the first correction after $a b$ is
$ (2 pi i)^(-1) sum_j (partial_(xi_j)a)(partial_(x_j)b) . $
It vanishes if $a$ is independent of $xi$, or if $b$ is independent of $x$; these are sufficient conditions, not necessary ones, since cancellations in the sum can also occur.]

#solution(<cha-noteC-ex-elliptic>)[Taking Fourier transforms gives
$ hat(P u)(xi)=(1+4 pi^2|xi|^2)hat(u)(xi) . $
Thus $hat(u)=hat(P u)/(1+4 pi^2|xi|^2)$. With the Bessel-potential norm based on $1+4 pi^2|xi|^2$,
$ norm(u)_(H^(s+2))=norm(P u)_(H^s) . $
The inverse multiplier is smooth and has order $-2$, so the identity is valid distributionally and the stated regularity follows. Unlike the local parametrix proof---which constructs an approximate inverse modulo a smoothing remainder on a cone without constant-coefficient hypotheses---this global Fourier argument inverts the constant-coefficient symbol $(1+4 pi^2|xi|^2)$ exactly on $RR^n$.]
#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Extended Note A --- Computational Physics: Sampling, Structure, and Scales])

#solution(<na-extA-ex-importance>)[
  For uniform $X$, $E(X^2)=1/3$ and $E(X^4)=1/5$, so the single-sample
  variance is $1/5 - 1/9 = 4/45$ and the estimator variance is $4/(45 N)$. Under
  $q(x)=3 x^2$, the weight $x^2/q(x)=1/3$ almost surely, giving the correct
  expectation $1/3$ and zero variance. The proposal is positive wherever the
  integrand is nonzero, apart from the measure-zero endpoint $x=0$, and the
  second moment is finite. The zero-variance result is specific to this
  integrand and proposal.
]

#solution(<na-extA-ex-mcmc>)[
  The stationary equations give $pi_0(0.2)=pi_1(0.4)$, hence
  $pi=(2/3, 1/3)$. Detailed balance holds because both off-diagonal flows equal
  $2/15$; the diagonal equations are automatic. The identity kernel
  $K=mat(1, 0; 0, 1)$ also satisfies detailed balance for this target, but it
  cannot move between states. It is not irreducible, and a chain started at
  state 0 remains there instead of converging to the target law.
]

#solution(<na-extA-ex-symplectic>)[
  Applying kick-drift-kick to $q'=p$, $p'=-omega^2 q$ yields
  $ q_(n+1) = (2 - omega^2 h^2) q_n - q_(n-1). $
  Setting $s = h omega > 0$, its characteristic equation is
  $ r^2 - (2 - s^2) r + 1 = 0. $
  For $0 < s < 2$, the quadratic formula gives the complex-conjugate roots
  $ r_(plus.minus) = 1 - s^2 / 2 plus.minus i s sqrt(1 - s^2 / 4), $
  which are distinct and lie on the unit circle since
  $abs(r_(plus.minus))^2 = (1 - s^2 / 2)^2 + s^2 (1 - s^2 / 4) = 1$. At $s = h omega = 2$,
  both roots coalesce to the repeated root $-1$, so the general recurrence solution
  $q_n = (A + B n)(-1)^n$ admits linear growth $n (-1)^n$ under perturbations; for
  $s > 2$, the real roots $1 - s^2 / 2 plus.minus s sqrt(s^2 / 4 - 1)$ satisfy
  $r_- < -1 < r_+ < 0$, causing exponential blowup. Hence strict stability holds
  exactly for $0 < h omega < 2$. Symplecticity preserves the two-form, not
  necessarily the exact Hamiltonian: the worked oscillator step in these notes
  changes energy from $0.5$ to $0.49998753125$ at $h=0.1$.
]

#solution(<na-extA-ex-multiscale>)[
  The series-layer coefficient is the harmonic mean
  $
    a_"eff" &= (1/(3 dot 2) + 2/(3 dot 5))^(-1) \
    &= (1/6 + 2/15)^(-1) \
    &= 10/3;
  $
  the arithmetic average is $2/3+10/3=4$. The cell approximation requires,
  among other things, a periodic microstructure with scale much smaller than
  the macroscopic scale and uniform ellipticity $0 < a_"min" <= a(y) <= a_"max" < infinity$.
  If those assumptions fail, this periodic effective coefficient need not
  describe the coarse problem.
]
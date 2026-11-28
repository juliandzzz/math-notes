"""Small, dependency-free Numerical Analysis examples.

The expected output is committed alongside this script. Fractions certify the
algebraic examples exactly; binary64 cases demonstrate a specific platform
arithmetic behavior, not a theorem about all implementations.
"""

from fractions import Fraction
from math import copysign, exp, sqrt


def main() -> None:
    # A mathematically associative sum whose binary64 evaluations differ.
    left_grouped = (1.0e16 + -1.0e16) + 1.0
    right_grouped = 1.0e16 + (-1.0e16 + 1.0)
    print(f"Binary64 sum grouping: left={left_grouped:.1f}, right={right_grouped:.1f}")
    assert left_grouped == 1.0 and right_grouped == 0.0

    # The small root of x² + 10¹⁶x + 1 = 0 is lost by the direct formula.
    a, b, c = 1.0, 1.0e16, 1.0
    discriminant = sqrt(b * b - 4.0 * a * c)
    direct = (-b + discriminant) / (2.0 * a)
    q = -0.5 * (b + copysign(discriminant, b))
    stable = c / q
    print(f"Quadratic small root: direct={direct:.1e}, stable={stable:.1e}, product={(-1.0e16) * stable:.1f}")
    assert direct == 0.0 and stable == -1.0e-16

    # Exact forward/centered finite differences for f(x)=x² at x=1.
    for h in (Fraction(1, 2), Fraction(1, 4), Fraction(1, 8)):
        forward = ((1 + h) ** 2 - 1) / h
        error = abs(forward - 2)
        print(f"Forward difference h={h}: value={forward}, exact error={error}")
    h = Fraction(1, 8)
    centered = ((1 + h) ** 2 - (1 - h) ** 2) / (2 * h)
    print(f"Centered difference for x²: value={centered}")
    assert centered == 2

    # Simpson's rule is exact here because x³ is in its polynomial exactness class.
    f = lambda x: x**3
    simpson = (f(Fraction(0)) + 4 * f(Fraction(1, 2)) + f(Fraction(1))) / 6
    print(f"Simpson integral of x³ on [0,1]: {simpson}")
    assert simpson == Fraction(1, 4)

    # One FTCS heat step on three interior cells, with zero boundary values.
    mu = Fraction(1, 4)
    u = [Fraction(1), Fraction(0), Fraction(0)]
    updated = [u[j] + mu * ((u[j - 1] if j else 0) - 2 * u[j] + (u[j + 1] if j + 1 < len(u) else 0)) for j in range(len(u))]
    print("Heat FTCS step (mu=1/4): " + ", ".join(map(str, updated)))
    assert updated == [Fraction(1, 2), Fraction(1, 4), Fraction(0)]

    # The alternating highest-frequency mode has amplification 1-4*mu.
    unstable_mu = Fraction(3, 4)
    amplification = 1 - 4 * unstable_mu
    exact_decay = exp(-3.0)
    print(f"FTCS Nyquist amplification (mu=3/4): {amplification}")
    print(f"Explicit Euler y'=-1000y, h=0.003: amplification={1 - 3:.1f}, exact={exact_decay:.11f}")
    assert amplification == -2 and (1 - 3) == -2 and 0 < exact_decay < 0.05


if __name__ == "__main__":
    main()

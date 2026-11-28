# Part XIII — Numerical Analysis and Scientific Computing: Reference Sources

The notes in `notes/parts/13-numerical-analysis/` are original self-contained expositions; no publisher PDFs, prose, or exercises are reproduced here. The table below records the consulted editions and official DOI records (metadata checked against Crossref and publisher pages on 2026-10-28 and 2026-10-31), and any local PDFs used during study are gitignored personal reading copies (never distributed with the repository).

## References

| Ref | Author(s) | Title & Edition | Official Source | License / Access | Scope Used |
| --- | --- | --- | --- | --- | --- |
| [H] | Nicholas J. Higham | *Accuracy and Stability of Numerical Algorithms*, 2nd ed. (SIAM, 2002; print ISBN 978-0-89871-521-7; eISBN 978-0-89871-802-7) | <https://doi.org/10.1137/1.9780898718027> | Commercial (cited only, no local copy) | Core Chs. 1–3, 5–8 (floating-point arithmetic, conditioning, backward stability, dense NLA) |
| [TB] | Lloyd N. Trefethen, David Bau III | *Numerical Linear Algebra* (SIAM, 1997; print ISBN 978-0-89871-361-9; eISBN 978-0-89871-957-4) | <https://doi.org/10.1137/1.9780898719574> | Commercial (cited only, no local copy) | Core Chs. 6–7 (LU, Cholesky, QR, least squares, eigenvalue algorithms) |
| [S] | Yousef Saad | *Iterative Methods for Sparse Linear Systems*, 2nd ed. (SIAM, 2003; print ISBN 978-0-89871-534-7; eISBN 978-0-89871-800-3) | <https://doi.org/10.1137/1.9780898718003> | Commercial (cited only, no local copy) | Core Ch. 7 (sparse storage, Krylov methods, Lanczos, preconditioning) |
| [T] | Lloyd N. Trefethen | *Approximation Theory and Approximation Practice, Extended Edition* (SIAM, 2019; print ISBN 978-1-61197-593-2; eISBN 978-1-61197-594-9) | <https://doi.org/10.1137/1.9781611975949> | Commercial (cited only, no local copy) | Core Ch. 4 (interpolation, polynomial and spectral approximation) |
| [L] | Randall J. LeVeque | *Finite Difference Methods for Ordinary and Partial Differential Equations: Steady-State and Time-Dependent Problems* (SIAM, 2007; print ISBN 978-0-89871-629-0; eISBN 978-0-89871-783-9) | <https://doi.org/10.1137/1.9780898717839> | Commercial (cited only, no local copy) | Core Chs. 8–9 (ODE time stepping, finite-difference PDE stability and convergence) |
| [EG] | Alexandre Ern, Jean-Luc Guermond | *Theory and Practice of Finite Elements* (Springer, 2004; print ISBN 978-1-4419-1918-2; eISBN 978-1-4757-4355-5) | <https://doi.org/10.1007/978-1-4757-4355-5> | Commercial (cited only, no local copy) | Core Ch. 9 (finite elements and Galerkin error estimates) |
| [RC] | Christian P. Robert, George Casella | *Monte Carlo Statistical Methods*, 2nd ed. (Springer, 2004; print ISBN 978-1-4419-1939-7; eISBN 978-1-4757-4145-2) | <https://doi.org/10.1007/978-1-4757-4145-2> | Commercial (cited only, no local copy) | Ext 1 (Monte Carlo, importance sampling, Metropolis–Hastings) |
| [MT] | Sean P. Meyn, Richard L. Tweedie, Peter W. Glynn | *Markov Chains and Stochastic Stability*, 2nd ed. (Cambridge University Press, 2009; print ISBN 978-0-521-73182-9; eISBN 978-0-511-62663-0) | <https://doi.org/10.1017/CBO9780511626630> | Commercial (cited only, no local copy) | Ext 1 (general-state-space Markov-chain ergodic theory) |
| [HLW] | Ernst Hairer, Christian Lubich, Gerhard Wanner | *Geometric Numerical Integration: Structure-Preserving Algorithms for Ordinary Differential Equations*, 2nd ed. (Springer, 2006; ISBN 3-540-30663-3) | <https://doi.org/10.1007/3-540-30666-8> | Commercial (cited only, no local copy) | Ext 1 (symplectic integrators and backward-error analysis) |
| [PS] | Grigorios A. Pavliotis, Andrew M. Stuart | *Multiscale Methods: Averaging and Homogenization* (Springer, 2008; print ISBN 978-0-387-73828-4; eISBN 978-0-387-73829-1) | <https://doi.org/10.1007/978-0-387-73829-1> | Commercial (cited only, no local copy) | Ext 1 (multiscale averaging and homogenization) |

## Reproducible Examples

- Dependency-free Python standard-library examples: `python3 notes/parts/13-numerical-analysis/examples/reproducible.py`
- Expected output: `notes/parts/13-numerical-analysis/examples/expected.txt`
- Lean exact-arithmetic companion: `lean/NumericalAnalysis/Quadrature.lean`

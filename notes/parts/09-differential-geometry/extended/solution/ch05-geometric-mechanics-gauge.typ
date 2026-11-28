#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Extended Note E --- Geometric mechanics and gauge geometry])

#solution(<dg-extE-exercise-reduction>)[
  Write $x = r cos theta$, $y = r sin theta$. Substitution into the canonical one-form
  gives $p_x dif x + p_y dif y = p_r dif r + J dif theta$, where
  $ p_r = (x p_x + y p_y) / r quad "and" quad J = x p_y - y p_x. $
  Hence at $J = ell$ the reduced
  Hamiltonian is
  $ H_ell = p_r^2 / (2m) + ell^2 / (2m r^2) + V(r), $
  with equations
  $ dot(r) = p_r / m quad "and" quad dot(p)_r = ell^2 / (m r^3) - V'(r). $
  The effective potential is
  $ V_("eff")(r) = V(r) + ell^2 / (2m r^2). $
  When $ell = 0$, the level includes the origin
  where the rotation action has a fixed point; the action is not free on the
  whole level, so the regular free-quotient theorem does not yield a smooth
  manifold there.
]

#solution(<dg-extE-exercise-holonomy>)[
  Write $i a = i x dif y$ for the local unitary connection potential. For the
  positively oriented rectangle $R = [0, w] times [0, h]$, Stokes' theorem gives
  $
    integral.cont_(partial R) a = integral_R dif a = w h,
  $
  because $dif a = dif x and dif y$. Solving the parallel-transport equation
  $dot(v) + i a(dot(gamma)) v = 0$ gives the multiplier $exp(-i w h)$. Under the
  gauge transformation $chi = x y$, the real coefficient becomes $a' = a + dif chi$.
  Since $integral.cont_(partial R) dif chi = 0$, the holonomy is unchanged, and
  the curvature coefficient remains $F' = dif a' = dif x and dif y$.
]

import Mathlib

namespace Q494

noncomputable def schwarzActual (X : ℂ → ℂ) (z : ℂ) : ℂ :=
  if X z = 0 then 1920
  else if (X z-16)*(X z+4) = 0 then (X z)^2 * (2*X z-12)^2 * (3/8)
  else (X z)^2 * (X z-16)^2 * (X z+4)^2 *
    (3/2*(deriv (deriv X) z)^2 - deriv (deriv (deriv X)) z * deriv X z) /
      (deriv X z)^4

open Filter Topology

theorem schwarz_actual_ordinary (X : ℂ → ℂ) (z : ℂ) (hx : AnalyticAt ℂ X z)
    (h0 : X z ≠ 0) (hr : (X z-16)*(X z+4) ≠ 0) (hd : deriv X z ≠ 0) :
    AnalyticAt ℂ (schwarzActual X) z := by
  have ha : AnalyticAt ℂ (fun u => (X u-16)*(X u+4)) z :=
    (hx.sub analyticAt_const).mul (hx.add analyticAt_const)
  have he : schwarzActual X =ᶠ[𝓝 z] fun u =>
      (X u)^2 * (X u-16)^2 * (X u+4)^2 *
        (3/2*(deriv (deriv X) u)^2 - deriv (deriv (deriv X)) u * deriv X u) /
          (deriv X u)^4 := by
    filter_upwards [hx.continuousAt.eventually_ne h0, ha.continuousAt.eventually_ne hr]
      with u hu hv
    simp only [schwarzActual, if_neg hu, if_neg hv]
  apply AnalyticAt.congr _ he.symm
  exact ((((hx.pow 2).mul ((hx.sub analyticAt_const).pow 2)).mul
    ((hx.add analyticAt_const).pow 2)).mul ((analyticAt_const.mul (hx.deriv.deriv.pow 2)).sub
      (hx.deriv.deriv.deriv.mul hx.deriv))).div (hx.deriv.pow 4) (pow_ne_zero _ hd)

end Q494

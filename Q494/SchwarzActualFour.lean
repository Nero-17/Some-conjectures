import Q494.SchwarzActual
import Q494.SchwarzActualJet
import Q494.SchwarzActualRing

namespace Q494
open Filter Topology

set_option maxHeartbeats 1000000 in
theorem schwarz_actual_four (X w : ℂ → ℂ) (z : ℂ)
    (hx : AnalyticAt ℂ X z) (hw : AnalyticAt ℂ w z) (h0 : w z = 0)
    (hd : deriv w z ≠ 0) (he : ∀ᶠ u in 𝓝 z, X u = w u ^ 4) :
    AnalyticAt ℂ (schwarzActual X) z := by
  have hx0 : X z = 0 := by rw [he.self_of_nhds, h0]; norm_num
  have ha : AnalyticAt ℂ (fun u => (X u-16)*(X u+4)) z :=
    (hx.sub analyticAt_const).mul (hx.add analyticAt_const)
  have hr : (X z-16)*(X z+4) ≠ 0 := by rw [hx0]; norm_num
  have h : schwarzActual X =ᶠ[𝓝 z] fun u =>
      ((w u)^4-16)^2*((w u)^4+4)^2 *
      (3/2*(12*(deriv w u)^2+4*w u*deriv (deriv w) u)^2-
        (24*(deriv w u)^3+36*w u*deriv w u*deriv (deriv w) u+
          4*(w u)^2*deriv (deriv (deriv w)) u)*(4*deriv w u)) /
      (256*(deriv w u)^4) := by
    filter_upwards [he, schwarz_actual_jet_four X w z hw he,
      ha.continuousAt.eventually_ne hr, hw.deriv.continuousAt.eventually_ne hd]
      with u hu jet hru hdu
    by_cases hwu : w u = 0
    · have hxu : X u = 0 := by rw [hu, hwu]; norm_num
      rw [schwarzActual, if_pos hxu, hwu]
      field_simp
      <;> ring
    · have hxu : X u ≠ 0 := hu.symm ▸ pow_ne_zero 4 hwu
      rw [schwarzActual, if_neg hxu, if_neg hru, hu, jet.2.2, jet.2.1, jet.1]
      exact schwarz_actual_ring_four _ _ _ _ hwu hdu
  apply AnalyticAt.congr _ h.symm
  have h2 : AnalyticAt ℂ (fun u => 12*(deriv w u)^2+4*w u*deriv (deriv w) u) z :=
    (analyticAt_const.mul (hw.deriv.pow 2)).add
      ((analyticAt_const.mul hw).mul hw.deriv.deriv)
  have h3 : AnalyticAt ℂ (fun u => 24*(deriv w u)^3+
      36*w u*deriv w u*deriv (deriv w) u+4*(w u)^2*deriv (deriv (deriv w)) u) z :=
    ((analyticAt_const.mul (hw.deriv.pow 3)).add
      (((analyticAt_const.mul hw).mul hw.deriv).mul hw.deriv.deriv)).add
      ((analyticAt_const.mul (hw.pow 2)).mul hw.deriv.deriv.deriv)
  exact (((((hw.pow 4).sub analyticAt_const).pow 2).mul
    (((hw.pow 4).add analyticAt_const).pow 2)).mul
    ((analyticAt_const.mul (h2.pow 2)).sub (h3.mul (analyticAt_const.mul hw.deriv)))).div
    (analyticAt_const.mul (hw.deriv.pow 4)) (mul_ne_zero (by norm_num) (pow_ne_zero 4 hd))

end Q494

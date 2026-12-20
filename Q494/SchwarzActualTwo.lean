import Q494.SchwarzActual
import Q494.SchwarzActualJet
import Q494.SchwarzActualRing

namespace Q494
open Filter Topology

set_option maxHeartbeats 2000000 in
theorem schwarz_actual_two (X w : ℂ → ℂ) (z a : ℂ)
    (hx : AnalyticAt ℂ X z) (hw : AnalyticAt ℂ w z) (h0 : w z = 0)
    (hd : deriv w z ≠ 0) (ha : (a-16)*(a+4) = 0)
    (he : ∀ᶠ u in 𝓝 z, X u = a+w u^2) :
    AnalyticAt ℂ (schwarzActual X) z := by
  have hz : X z ≠ 0 := by
    rw [he.self_of_nhds, h0]
    simp only [ne_eq, zero_pow (by decide : 2 ≠ 0), add_zero]
    intro h
    rw [h] at ha
    norm_num at ha
  have hn : 2*a-12+w z^2 ≠ 0 := by
    rcases mul_eq_zero.mp ha with h | h
    · rw [sub_eq_zero.mp h, h0]
      norm_num
    · have h' : a = -4 := by linear_combination h
      rw [h', h0]
      norm_num
  have hf : AnalyticAt ℂ (fun u => 2*a-12+w u^2) z := analyticAt_const.add (hw.pow 2)
  have eq : schwarzActual X =ᶠ[𝓝 z] fun u =>
      (a+w u^2)^2*(2*a-12+w u^2)^2 *
        (3/2*(2*(deriv w u)^2+2*w u*deriv (deriv w) u)^2-
        (6*deriv w u*deriv (deriv w) u+2*w u*deriv (deriv (deriv w)) u)*
        (2*w u*deriv w u)) / (16*(deriv w u)^4) := by
    filter_upwards [he, hx.continuousAt.eventually_ne hz, hw.deriv.continuousAt.eventually_ne hd,
      hf.continuousAt.eventually_ne hn, schwarz_actual_jet_two X w z a hw he]
      with u hu hx' hb hn' hj
    rw [schwarzActual, if_neg hx', hu]
    by_cases h : w u = 0
    · simp only [h, zero_pow (by decide : 2 ≠ 0), add_zero, ha, if_true]
      field_simp <;> ring
    · have hr : (a+w u^2-16)*(a+w u^2+4) ≠ 0 := by
        have heq : (a+w u^2-16)*(a+w u^2+4) = w u^2*(2*a-12+w u^2) := by
          linear_combination ha
        rw [heq]
        exact mul_ne_zero (pow_ne_zero _ h) hn'
      rw [if_neg hr, hj.1, hj.2.1, hj.2.2]
      exact schwarz_actual_ring_two a (w u) _ _ _ h hb ha
  apply AnalyticAt.congr _ eq.symm
  exact ((((analyticAt_const.add (hw.pow 2)).pow 2).mul (hf.pow 2)).mul
    ((analyticAt_const.mul (((analyticAt_const.mul (hw.deriv.pow 2)).add
      ((analyticAt_const.mul hw).mul hw.deriv.deriv)).pow 2)).sub
      ((((analyticAt_const.mul hw.deriv).mul hw.deriv.deriv).add
        ((analyticAt_const.mul hw).mul hw.deriv.deriv.deriv)).mul
        ((analyticAt_const.mul hw).mul hw.deriv)))).div
    (analyticAt_const.mul (hw.deriv.pow 4)) (mul_ne_zero (by norm_num) (pow_ne_zero _ hd))

end Q494

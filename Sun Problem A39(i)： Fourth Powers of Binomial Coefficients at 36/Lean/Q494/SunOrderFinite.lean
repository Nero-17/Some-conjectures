import Q494.SunEta
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral

namespace Q494.Eta
open Q494.Modular Complex Filter

theorem sunU_analytic {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ sunU z := by
  have hd : DifferentiableOn ℂ sunU {w : ℂ | 0 < w.im} :=
    fun w hw => (sunU_regular w hw).2.differentiableWithinAt
  exact hd.analyticOnNhd (isOpen_lt continuous_const continuous_im) z hz

theorem actualX_analytic {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ actualX z := by
  change AnalyticAt ℂ (fun w => sunU w + 6 + 25 / sunU w) z
  have h := sunU_analytic hz
  exact (h.add analyticAt_const).add (analyticAt_const.div h (sunU_regular z hz).1)

theorem actualX_order_ne_top {z : ℂ} (hz : 0 < z.im) :
    analyticOrderAt actualX z ≠ ⊤ := by
  intro ht
  have ha : AnalyticOnNhd ℂ actualX {w : ℂ | 0 < w.im} :=
    fun _ hw => actualX_analytic hw
  have he : Set.EqOn actualX (fun _ => 0) {w : ℂ | 0 < w.im} :=
    ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_halfSpace_im_gt 0).isPreconnected hz (analyticOrderAt_eq_top.mp ht)
  have hzero : actualX ((1 : ℝ) * I) = 0 :=
    he (show ((1 : ℝ) : ℂ) * I ∈ {w : ℂ | 0 < w.im} by simp)
  obtain ⟨u, hu, heq⟩ := u_imaginary_positive 1 (by norm_num)
  unfold actualX at hzero
  rw [heq] at hzero
  have hreal : u + 6 + 25 / u = 0 := by exact_mod_cast hzero
  exact (ne_of_gt (show 0 < u + 6 + 25 / u by positivity)) hreal

end Q494.Eta

import Q494.EtaCMClosed
import Q494.SunOrderFinal
import Q494.T1CMArithmetic

namespace Q494.Modular
open Q494.Eta

theorem split50_sunH_ne {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) :
    sunH sunU (cmRadical / 10) ≠ 0 := by
  have hx : actualX cmTau ≠ 0 := by
    rw [(cm_closed h).1]
    norm_num
  change (1 / actualX cmTau) * sunTheta sunU cmTau ≠ 0
  exact mul_ne_zero (div_ne_zero one_ne_zero hx) (sun_theta_ne h cmTau_im_pos hx)

end Q494.Modular

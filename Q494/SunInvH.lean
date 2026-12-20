import Q494.SunInvHCore
import Q494.SunOrderFinal

namespace Q494.Modular
open Q494.Eta

theorem sunInvH_analytic {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : Eta.RouseWebb ModularForm.eta ord) (z : ℂ) (hz : 0 < z.im) :
    AnalyticAt ℂ sunInvH z := by
  by_cases hx : actualX z = 0
  · obtain ⟨h4,h3⟩ := sun_order_zero h hz hx
    exact sun_quotient_analytic (actualX_analytic hz) (sunTheta_analytic hz) h4 h3
  · exact (actualX_analytic hz).div (sunTheta_analytic hz) (sun_theta_ne h hz hx)

theorem sun_slash_inv_analytic {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : Eta.RouseWebb ModularForm.eta ord) (M : IntMat) (z : ℂ) (hd : 0 < M.det) (hz : 0 < z.im) :
    AnalyticAt ℂ (fun w => 1 / slashTwo (sunH sunU) M w) z :=
  sun_slash_inv_aux M z hd hz (sunInvH_analytic h _ (positive_action M z hd hz).2)

end Q494.Modular


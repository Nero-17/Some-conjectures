import Q494.SunOrderAux


namespace Q494.Modular
open Q494.Eta
namespace OrderData

theorem sun_order_zero (h : SunOrderIdentity)
    {z : ℂ} (hz : 0 < z.im) (hx : actualX z = 0) :
    analyticOrderAt actualX z = 4 ∧ analyticOrderAt (sunTheta sunU) z = 3 :=
  sun_order_zero_aux hz hx theta24Delta (sun_delta_regular hz).1 (sun_delta_regular hz).2
    h

theorem sun_theta_ne (h : SunOrderIdentity)
    {z : ℂ} (hz : 0 < z.im) (hx : actualX z ≠ 0) : sunTheta sunU z ≠ 0 :=
  sun_theta_ne_aux h hz hx

theorem sun_deriv_ne (h : SunOrderIdentity)
    {z : ℂ} (hz : 0 < z.im) (hx : actualX z ≠ 0) (hp : actualX z ≠ 16)
    (hm : actualX z ≠ -4) : deriv actualX z ≠ 0 := by
  rw [sun_deriv_eq hz]
  exact mul_ne_zero (sun_factor_ne hz hp hm) (sun_theta_ne h hz hx)

theorem sun_order_plus (h : SunOrderIdentity)
    {z : ℂ} (hz : 0 < z.im) (hx : actualX z = 16) :
    analyticOrderAt (fun w => actualX w - 16) z = 2 := by
  rw [show (16 : ℂ) = 6 + 2 * 5 by norm_num] at hx ⊢
  exact sun_order_branch_aux h hz (by norm_num) (by norm_num) hx

theorem sun_order_minus (h : SunOrderIdentity)
    {z : ℂ} (hz : 0 < z.im) (hx : actualX z = -4) :
    analyticOrderAt (fun w => actualX w - (-4)) z = 2 := by
  rw [show (-4 : ℂ) = 6 + 2 * (-5) by norm_num] at hx ⊢
  exact sun_order_branch_aux h hz (by norm_num) (by norm_num) hx

end OrderData
end Q494.Modular

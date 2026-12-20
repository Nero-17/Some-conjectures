import Q494.SunOrderData
import Q494.Theta24Final

namespace Q494.Modular
open Q494.Eta
variable {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}

theorem sun_order_zero (h : RouseWebb ModularForm.eta ord)
    {z : ℂ} (hz : 0 < z.im) (hx : actualX z = 0) :
    analyticOrderAt actualX z = 4 ∧ analyticOrderAt (sunTheta sunU) z = 3 :=
  OrderData.sun_order_zero (theta24_identity h) hz hx

theorem sun_theta_ne (h : RouseWebb ModularForm.eta ord)
    {z : ℂ} (hz : 0 < z.im) (hx : actualX z ≠ 0) : sunTheta sunU z ≠ 0 :=
  OrderData.sun_theta_ne (theta24_identity h) hz hx

theorem sun_deriv_ne (h : RouseWebb ModularForm.eta ord)
    {z : ℂ} (hz : 0 < z.im) (hx : actualX z ≠ 0) (hp : actualX z ≠ 16)
    (hm : actualX z ≠ -4) : deriv actualX z ≠ 0 :=
  OrderData.sun_deriv_ne (theta24_identity h) hz hx hp hm

theorem sun_order_plus (h : RouseWebb ModularForm.eta ord)
    {z : ℂ} (hz : 0 < z.im) (hx : actualX z = 16) :
    analyticOrderAt (fun w => actualX w - 16) z = 2 :=
  OrderData.sun_order_plus (theta24_identity h) hz hx

theorem sun_order_minus (h : RouseWebb ModularForm.eta ord)
    {z : ℂ} (hz : 0 < z.im) (hx : actualX z = -4) :
    analyticOrderAt (fun w => actualX w - (-4)) z = 2 :=
  OrderData.sun_order_minus (theta24_identity h) hz hx

end Q494.Modular

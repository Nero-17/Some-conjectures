import Q494.SunTraceHolo
import Q494.ModularClearProduct
import Q494.ModularAnalyticCoeff
import Q494.ModularSunInvariant

namespace Q494.Modular
open Filter Topology Polynomial Q494.Eta

theorem sun_root_cleared (p : ℕ) [NeZero p] (i : Option (ZMod p))
    (hz0 : ∀ z : ℂ, 0 < z.im → actualX z = 0 → sunTheta sunU z = 0)
    (hi : ∀ z : ℂ, 0 < z.im →
      AnalyticAt ℂ (fun w => (slashTwo (sunH sunU) (hecke p i) w)⁻¹) z)
    (z : ℂ) (hz : 0 < z.im) :
    AnalyticAt ℂ (fun w => actualX w * traceRoot p (sunH sunU) (hecke p i) w) z := by
  have ha : AnalyticAt ℂ (fun w => (p : ℂ) * sunTheta sunU w *
      (slashTwo (sunH sunU) (hecke p i) w)⁻¹) z :=
    (analyticAt_const.mul (sunTheta_reg z hz)).mul (hi z hz)
  apply ha.congr
  have hopen : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.im :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
  filter_upwards [hopen] with w hw
  have hc : actualX w * sunH sunU w = sunTheta sunU w := by
    change actualX w * (1 / actualX w * sunTheta sunU w) = sunTheta sunU w
    by_cases h : actualX w = 0
    · rw [hz0 w hw h, mul_zero, mul_zero]
    rw [← mul_assoc, mul_one_div_cancel h, one_mul]
  rw [traceRoot, div_eq_mul_inv, ← mul_assoc (actualX w), mul_left_comm (actualX w), hc]

theorem sun_product_holo (p : ℕ) [NeZero p]
    (hz0 : ∀ z : ℂ, 0 < z.im → actualX z = 0 → sunTheta sunU z = 0)
    (hi : ∀ i : Option (ZMod p), ∀ z : ℂ, 0 < z.im →
      AnalyticAt ℂ (fun w => (slashTwo (sunH sunU) (hecke p i) w)⁻¹) z)
    (j : ℕ) (z : ℂ) (hz : 0 < z.im) :
    AnalyticAt ℂ (fun w => actualX w ^ (p+1) *
      (∏ i : Option (ZMod p), (X - C (traceRoot p (sunH sunU) (hecke p i) w))).coeff j) z := by
  have hu : AnalyticAt ℂ sunU z := by
    apply DifferentiableOn.analyticAt (s := {x : ℂ | 0 < x.im})
    · exact fun w hw => (sunU_regular w hw).2.differentiableWithinAt
    · exact (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
  have hx : AnalyticAt ℂ actualX z := by
    change AnalyticAt ℂ (fun w => sunU w + 6 + 25 / sunU w) z
    exact (hu.add analyticAt_const).add (analyticAt_const.div hu (sunU_regular z hz).1)
  have he (w : ℂ) := clear_product_coeff (actualX w)
    (fun i : Option (ZMod p) => traceRoot p (sunH sunU) (hecke p i) w) j
  simp only [Fintype.card_option, ZMod.card] at he
  simp_rw [he]
  exact analytic_product_coeff actualX (fun i w =>
    actualX w * traceRoot p (sunH sunU) (hecke p i) w) z hx
    (fun i => sun_root_cleared p i hz0 (hi i) z hz) j

end Q494.Modular

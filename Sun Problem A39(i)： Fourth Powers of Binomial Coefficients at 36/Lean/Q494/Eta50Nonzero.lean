import Q494.SunInvH

namespace Q494.Modular
open Q494.Eta

theorem eta50_units_ne {z : ℂ} (hz : 0 < z.im) :
    quotient ModularForm.eta hRow z ≠ 0 ∧ sunU z ≠ 0 ∧ theta24Delta z ≠ 0 :=
  ⟨quotient_ne_zero (fun _ hw => ModularForm.eta_ne_zero hw) hRow z hz,
    (sunU_regular z hz).1, (sun_delta_regular hz).2⟩

theorem eta50_action_units_ne (M : IntMat) {z : ℂ} (hd : 0 < M.det)
    (hz : 0 < z.im) :
    quotient ModularForm.eta hRow (fracAct M z) ≠ 0 ∧
    sunU (fracAct M z) ≠ 0 ∧ theta24Delta (fracAct M z) ≠ 0 :=
  eta50_units_ne (positive_action M z hd hz).2

theorem eta50_inv_ne {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) {z : ℂ} (hz : 0 < z.im)
    (hx : actualX z ≠ 0) : sunTheta sunU z ≠ 0 ∧ sunInvH z ≠ 0 :=
  ⟨sun_theta_ne h hz hx, div_ne_zero hx (sun_theta_ne h hz hx)⟩

theorem eta50_slash_denominators_ne (M : IntMat) {z : ℂ}
    (hd : 0 < M.det) (hz : 0 < z.im) :
    (M.det : ℂ) ≠ 0 ∧ rowValue M 1 z ≠ 0 ∧
    rowValue M 1 z ^ 2 / (M.det : ℂ) ≠ 0 := by
  have hd' : (M.det : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hr : rowValue M 1 z ≠ 0 := (positive_action M z hd hz).1
  exact ⟨hd', hr, div_ne_zero (pow_ne_zero 2 hr) hd'⟩

end Q494.Modular

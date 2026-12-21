import Q494.SunInvH

namespace Q494.Modular
open Q494.Eta Filter Topology

theorem eta50_log_deriv {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : RouseWebb ModularForm.eta ord) {z : ℂ} (hz : 0 < z.im)
    (hx : actualX z ≠ 0) :
    24 * deriv (sunTheta sunU) z / sunTheta sunU z =
      18 * deriv actualX z / actualX z + deriv theta24Delta z / theta24Delta z := by
  have ht := sun_theta_ne h hz hx
  obtain ⟨ha,hd⟩ := sun_delta_regular hz
  have he : (fun w => sunTheta sunU w ^ 24) =ᶠ[𝓝 z]
      (fun w => actualX w ^ 18 * theta24Delta w) := by
    have ho : IsOpen {w : ℂ | 0 < w.im} :=
      isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [ho.mem_nhds hz] with w hw
    exact theta24_identity h w hw
  have hl := (sunTheta_analytic hz).differentiableAt.hasDerivAt.pow 24
  have hr := ((actualX_analytic hz).differentiableAt.hasDerivAt.pow 18).mul
    ha.differentiableAt.hasDerivAt
  have e := (hl.congr_of_eventuallyEq he.symm).unique hr
  norm_num at e
  apply mul_right_cancel₀ (pow_ne_zero 24 ht)
  calc
    _ = 24 * sunTheta sunU z ^ 23 * deriv (sunTheta sunU) z := by
      field_simp
      <;> ring
    _ = 18 * actualX z ^ 17 * deriv actualX z * theta24Delta z +
        actualX z ^ 18 * deriv theta24Delta z := by linear_combination e
    _ = _ := by
      rw [show sunTheta sunU z ^ 24 = actualX z ^ 18 * theta24Delta z from
        theta24_identity h z hz]
      field_simp
      <;> ring

end Q494.Modular

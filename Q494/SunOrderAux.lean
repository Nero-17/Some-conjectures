import Q494.SunOrderCore
import Q494.Theta24Delta

namespace Q494.Modular
open Q494.Eta

theorem sun_delta_regular {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ theta24Delta z ∧ theta24Delta z ≠ 0 := by
  have h (a : ℂ) (ha : 0 < (a*z).im) :
      AnalyticAt ℂ (fun w => ModularForm.eta (a*w)) z ∧ ModularForm.eta (a*z) ≠ 0 := by
    refine ⟨?_, ModularForm.eta_ne_zero ha⟩
    have hd : DifferentiableOn ℂ (fun w => ModularForm.eta (a*w))
        {w : ℂ | 0 < (a*w).im} := fun w hw =>
      ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw).comp w
        ((hasDerivAt_id' w).differentiableAt.const_mul a)).differentiableWithinAt
    exact hd.analyticOnNhd (isOpen_lt continuous_const
      (Complex.continuous_im.comp (continuous_const.mul continuous_id))) z ha
  have h1 := h 1 (by simpa using hz)
  simp only [one_mul] at h1
  have h2 := h 2 (by simp [Complex.mul_im]; positivity)
  have h5 := h 5 (by simp [Complex.mul_im]; positivity)
  have h10 := h 10 (by simp [Complex.mul_im]; positivity)
  exact ⟨(((h1.1.mul h2.1).mul h5.1).mul h10.1).pow 24,
    pow_ne_zero _ (mul_ne_zero (mul_ne_zero (mul_ne_zero h1.2 h2.2) h5.2) h10.2)⟩

def SunOrderIdentity : Prop :=
  ∀ z : ℂ, 0 < z.im → sunTheta sunU z ^ 24 = actualX z ^ 18 * theta24Delta z

theorem sun_theta_ne_aux (hid : SunOrderIdentity) {z : ℂ} (hz : 0 < z.im)
    (hx : actualX z ≠ 0) : sunTheta sunU z ≠ 0 := by
  intro e
  have h := hid z hz
  rw [e, zero_pow (by decide : 24 ≠ 0)] at h
  exact mul_ne_zero (pow_ne_zero 18 hx) (sun_delta_regular hz).2 h.symm

theorem sun_order_branch_aux (hid : SunOrderIdentity) {z a : ℂ} (hz : 0 < z.im)
    (ha : a^2 = 25) (hn : 6 + 2*a ≠ 0) (hx : actualX z = 6 + 2*a) :
    analyticOrderAt (fun w => actualX w - (6 + 2*a)) z = 2 := by
  have ht := sun_theta_ne_aux hid hz (by rw [hx]; exact hn)
  have hd : deriv sunU z ≠ 0 := by
    intro e
    apply ht
    simp [sunTheta, e]
  exact sun_order_branch (sunU_analytic hz) (sunU_regular z hz).1 hd ha hx

end Q494.Modular

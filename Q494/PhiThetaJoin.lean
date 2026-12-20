import Q494.SunEta
import Q494.PhiThetaSlope
import Q494.PhiThetaRatio

namespace Q494.Modular
open Q494.Eta

theorem sunTheta_axis_ne_zero (y : ℝ) (hy : 0 < y) :
    sunTheta sunU (Complex.I * (y : ℂ)) ≠ 0 := by
  have hz : 0 < (Complex.I * (y : ℂ)).im := by simpa using hy
  obtain ⟨hne, hd⟩ := sunU_regular _ hz
  have hpos : 0 < (sunU (Complex.I * (y : ℂ))).re := by
    obtain ⟨a, ha, he⟩ := u_imaginary_positive y hy
    rw [sunU, mul_comm Complex.I, he, Complex.ofReal_re]
    exact ha
  have hder := axis_deriv_ne_zero sunU y hy hd hpos
    (fun _ _ ha hab => axisU_scaled_mono ha hab)
  unfold sunTheta
  exact div_ne_zero (neg_ne_zero.mpr (div_ne_zero hder hne))
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)

theorem sunTheta_cm_ne_zero : sunTheta sunU (cmRadical / 10) ≠ 0 := by
  have he : cmRadical / 10 = Complex.I * ((Real.sqrt 30 / 10 : ℝ) : ℂ) := by
    unfold cmRadical
    push_cast
    ring
  rw [he]
  exact sunTheta_axis_ne_zero _ (by positivity)

end Q494.Modular

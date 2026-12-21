import Mathlib

namespace Q494.Eta
noncomputable section

def cmTau : ℂ := Complex.I * (Real.sqrt 30 : ℂ) / 10

theorem cmTau_re : cmTau.re = 0 := by
  rw [cmTau, show (10 : ℂ) = ((10 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
  simp

theorem cmTau_im : cmTau.im = Real.sqrt 30 / 10 := by
  rw [cmTau, show (10 : ℂ) = ((10 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
  simp

theorem cmTau_im_pos : 0 < cmTau.im := by
  rw [cmTau_im]
  positivity

theorem cmTau_ne_zero : cmTau ≠ 0 := by
  intro h
  have := cmTau_im_pos
  rw [h, Complex.zero_im] at this
  exact lt_irrefl _ this

theorem cmTau_sq : cmTau ^ 2 = -(3 / 10 : ℂ) := by
  have h : (Real.sqrt 30 : ℂ) ^ 2 = 30 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 30)
  rw [cmTau, div_pow, mul_pow, Complex.I_sq, h]
  norm_num

theorem cmTau_fricke : cmTau / 3 = -1 / (10 * cmTau) := by
  apply (eq_div_iff (mul_ne_zero (by norm_num) cmTau_ne_zero)).mpr
  calc
    _ = (10 / 3 : ℂ) * cmTau ^ 2 := by ring
    _ = -1 := by rw [cmTau_sq]; norm_num

def cmQ : ℝ := Real.exp (-2 * Real.pi * cmTau.im)

theorem cmQ_pos : 0 < cmQ := Real.exp_pos _

theorem cmQ_lt_one : cmQ < 1 := by
  apply Real.exp_lt_one_iff.mpr
  have h := cmTau_im_pos
  have hp := Real.pi_pos
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hp) h

theorem cmQ_exp : Complex.exp (2 * Real.pi * Complex.I * cmTau) = (cmQ : ℂ) := by
  rw [cmQ, Complex.ofReal_exp]
  congr 1
  have h : cmTau = (cmTau.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [cmTau_re]
  push_cast
  calc
    _ = 2 * (Real.pi : ℂ) * Complex.I * ((cmTau.im : ℂ) * Complex.I) :=
      congrArg (fun t : ℂ => 2 * (Real.pi : ℂ) * Complex.I * t) h
    _ = 2 * (Real.pi : ℂ) * (cmTau.im : ℂ) * Complex.I ^ 2 := by ring
    _ = _ := by rw [Complex.I_sq]; ring

end
end Q494.Eta

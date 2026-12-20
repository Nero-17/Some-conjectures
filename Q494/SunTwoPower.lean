import Q494.SunCosets
import Q494.EtaJoin

namespace Q494.Modular
open ModularForm

set_option maxHeartbeats 1200000 in
theorem sunU_two_pow
    (delta : ∀ (M : IntMat), M.det = 1 → ∀ (z : ℂ), 0 < z.im →
      eta (fracAct M z)^24 = rowValue M 1 z ^ 12 * eta z ^ 24)
    (z : ℂ) (hz : 0 < z.im) :
    sunU (fracAct sunTwo z)^12 = sunU z^12 := by
  have h2 : 0 < (2*z).im := by simp [Complex.mul_im]; positivity
  have h5 : 0 < (5*z).im := by simp [Complex.mul_im]; positivity
  have h10 : 0 < (10*z).im := by simp [Complex.mul_im]; positivity
  have hd : 10*z-4 ≠ 0 := by
    simpa [sunTwo,rowValue,sub_eq_add_neg] using
      (positive_action sunTwo z (by norm_num [sunTwo,Matrix.det_fin_two]) hz).1
  have he : 5*z-2 ≠ 0 := by
    intro e
    apply hd
    linear_combination 2 * e
  have a := delta !![1,-1;5,-4] (by norm_num [Matrix.det_fin_two]) _ h2
  have b := delta !![2,-1;5,-2] (by norm_num [Matrix.det_fin_two]) _ hz
  have c := delta !![1,-5;1,-4] (by norm_num [Matrix.det_fin_two]) _ h10
  have d := delta !![2,-5;1,-2] (by norm_num [Matrix.det_fin_two]) _ h5
  have e1 : fracAct !![1,-1;5,-4] (2*z) = fracAct sunTwo z := by
    norm_num [fracAct,rowValue,sunTwo]; ring_nf
  have e2 : fracAct !![2,-1;5,-2] z = 2 * fracAct sunTwo z := by
    norm_num [fracAct,rowValue,sunTwo,← sub_eq_add_neg]
    rw [show (10:ℂ)*z-4 = 2*(5*z-2) by ring]
    field_simp <;> ring
  have e5 : fracAct !![1,-5;1,-4] (10*z) = 5 * fracAct sunTwo z := by
    norm_num [fracAct,rowValue,sunTwo]
    ring
  have e10 : fracAct !![2,-5;1,-2] (5*z) = 10 * fracAct sunTwo z := by
    norm_num [fracAct,rowValue,sunTwo,← sub_eq_add_neg]
    rw [show (10:ℂ)*z-4 = 2*(5*z-2) by ring]
    field_simp <;> ring
  rw [e1,show rowValue !![1,-1;5,-4] 1 (2*z) = 10*z-4 by norm_num [rowValue]; ring] at a
  rw [e2,show rowValue !![2,-1;5,-2] 1 z = 5*z-2 by norm_num [rowValue] <;> ring] at b
  rw [e5,show rowValue !![1,-5;1,-4] 1 (10*z) = 10*z-4 by norm_num [rowValue] <;> ring] at c
  rw [e10,show rowValue !![2,-5;1,-2] 1 (5*z) = 5*z-2 by norm_num [rowValue] <;> ring] at d
  unfold sunU
  rw [Eta.u_formula,Eta.u_formula,← pow_mul,← pow_mul,show (2:ℕ)*12 = 24 by decide]
  simp only [div_pow,mul_pow,a,b,c,d]
  rw [mul_mul_mul_comm ((10*z-4)^12) _ ((5*z-2)^12),
    mul_mul_mul_comm ((10*z-4)^12) _ ((5*z-2)^12),
    mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero 12 hd) (pow_ne_zero 12 he))]
  rw [mul_comm (eta (2*z)^24),mul_comm (eta (10*z)^24)]

end Q494.Modular


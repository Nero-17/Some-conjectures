import Q494.SunCosets
import Q494.SunDelta

namespace Q494.Modular
open ModularForm

noncomputable def theta24Delta (z : ℂ) :=
  (eta z * eta (2*z) * eta (5*z) * eta (10*z))^24

set_option maxHeartbeats 1600000 in
theorem theta24Delta_two (z : ℂ) (hz : 0 < z.im) :
    theta24Delta (fracAct sunTwo z) =
      (rowValue sunTwo 1 z ^ 2 / 2)^24 * theta24Delta z := by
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
  have a := sun_delta !![1,-1;5,-4] (by norm_num [Matrix.det_fin_two]) _ h2
  have b := sun_delta !![2,-1;5,-2] (by norm_num [Matrix.det_fin_two]) _ hz
  have c := sun_delta !![1,-5;1,-4] (by norm_num [Matrix.det_fin_two]) _ h10
  have d := sun_delta !![2,-5;1,-2] (by norm_num [Matrix.det_fin_two]) _ h5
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
  rw [show rowValue sunTwo 1 z = 10*z-4 by norm_num [sunTwo,rowValue] <;> ring]
  unfold theta24Delta
  simp only [mul_pow,a,b,c,d]
  rw [show 10*z-4 = 2*(5*z-2) by ring]
  ring

private theorem theta24Delta_S (z : ℂ) (hz : 0 < z.im) :
    eta (-1 / z)^24 = z^12 * eta z^24 := by
  simpa [fracAct, rowValue] using
    sun_delta !![0,-1;1,0] (by norm_num [Matrix.det_fin_two]) z hz

set_option maxHeartbeats 1600000 in
theorem theta24Delta_ten (z : ℂ) (hz : 0 < z.im) :
    theta24Delta (fracAct sunTen z) =
      (rowValue sunTen 1 z ^ 2 / 10)^24 * theta24Delta z := by
  have h2 : 0 < (2*z).im := by simp [Complex.mul_im]; positivity
  have h5 : 0 < (5*z).im := by simp [Complex.mul_im]; positivity
  have h10 : 0 < (10*z).im := by simp [Complex.mul_im]; positivity
  have e : fracAct sunTen z = -1 / (10*z) := by norm_num [fracAct,sunTen,rowValue]
  have r : rowValue sunTen 1 z = 10*z := by norm_num [sunTen,rowValue]
  unfold theta24Delta
  simp only [mul_pow, e, r, show 2 * (-1 / (10*z)) = -1 / (5*z) by ring,
    show 5 * (-1 / (10*z)) = -1 / (2*z) by ring,
    show 10 * (-1 / (10*z)) = -1 / z by ring,
    theta24Delta_S _ h10, theta24Delta_S _ h5, theta24Delta_S _ h2, theta24Delta_S _ hz]
  ring

private theorem theta24Delta_scale (M : IntMat) (hm : M.det = 1)
    (k : ℤ) (hk : 0 < k) (hc : k ∣ M 1 0) (z : ℂ) (hz : 0 < z.im) :
    eta (k * fracAct M z)^24 = rowValue M 1 z ^ 12 * eta (k*z)^24 := by
  obtain ⟨c,hc⟩ := hc
  let N : IntMat := !![M 0 0,k*M 0 1;c,M 1 1]
  have hn : N.det = 1 := by
    rw [Matrix.det_fin_two,hc] at hm
    simp [N,Matrix.det_fin_two]
    linear_combination hm
  have hd : rowValue N 1 (k*z) = rowValue M 1 z := by
    simp [rowValue,N,hc]
    ring
  have ht : rowValue N 0 (k*z) = k * rowValue M 0 z := by
    simp [rowValue,N]
    ring
  have he : fracAct N (k*z) = k * fracAct M z := by
    unfold fracAct
    rw [hd,ht,mul_div_assoc]
  have hp : 0 < ((k : ℂ)*z).im := by
    simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hk) hz
  simpa only [he,hd] using sun_delta N hn _ hp

theorem theta24Delta_gamma (M : IntMat) (hm : M.det = 1) (hc : (10 : ℤ) ∣ M 1 0)
    (z : ℂ) (hz : 0 < z.im) :
    theta24Delta (fracAct M z) = rowValue M 1 z ^ 48 * theta24Delta z := by
  have h2 := theta24Delta_scale M hm 2 (by decide) (dvd_trans (by decide : (2 : ℤ) ∣ 10) hc) z hz
  have h5 := theta24Delta_scale M hm 5 (by decide) (dvd_trans (by decide : (5 : ℤ) ∣ 10) hc) z hz
  have h10 := theta24Delta_scale M hm 10 (by decide) hc z hz
  norm_num only [Int.cast_ofNat] at h2 h5 h10
  unfold theta24Delta
  simp only [mul_pow, sun_delta M hm z hz, h2, h5, h10]
  ring

end Q494.Modular

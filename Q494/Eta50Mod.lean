import Q494.Theta24Final
import Q494.SunInvH

namespace Q494.Modular
open Q494.Eta

theorem sunInvH_pow24_mul_delta {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : Eta.RouseWebb ModularForm.eta ord) (z : ℂ) (hz : 0 < z.im) :
    sunInvH z ^ 24 * theta24Delta z = actualX z ^ 6 := by
  have ht : sunTheta sunU z ^ 24 = actualX z ^ 18 * theta24Delta z :=
    theta24_identity h z hz
  rw [sunInvH, div_pow, ht]
  by_cases hx : actualX z = 0
  · simp [hx]
  have hd : theta24Delta z ≠ 0 := (sun_delta_regular hz).2
  rw [div_mul_eq_mul_div]
  apply (div_eq_iff (mul_ne_zero (pow_ne_zero 18 hx) hd)).mpr
  ring

theorem sun_slash_inv_pow24_mul_delta {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ}
    (h : Eta.RouseWebb ModularForm.eta ord) (M : IntMat) (z : ℂ)
    (hd : 0 < M.det) (hz : 0 < z.im) :
    (1 / slashTwo (sunH sunU) M z) ^ 24 * theta24Delta (fracAct M z) =
      (rowValue M 1 z ^ 2 / (M.det : ℂ)) ^ 24 * actualX (fracAct M z) ^ 6 := by
  rw [sun_slash_inv_eq, mul_pow, mul_assoc,
    sunInvH_pow24_mul_delta h _ (positive_action M z hd hz).2]

end Q494.Modular

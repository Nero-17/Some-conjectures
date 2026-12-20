import Q494.DigitWTheta

namespace Q494
open PowerSeries

set_option maxHeartbeats 1200000 in
theorem cusp_eta_diff {R : Type*} [CommRing R] (U W : PowerSeries R) (hu : U*W=1) :
    digitTheta (U+6*X+25*X^2*W) =
      (U+6*X+25*X^2*W) - (1-digitTheta U*W)*(U-25*X^2*W) := by
  have h : digitTheta U * W + U * digitTheta W = 0 := by
    rw [← digitTheta_mul, hu]
    simp [digitTheta]
  have ha (f g : PowerSeries R) : digitTheta (f+g) = digitTheta f + digitTheta g := by
    simp only [digitTheta, map_add, mul_add]
  have hc (n : ℕ) : digitTheta (n : PowerSeries R) = 0 := by
    induction n with
    | zero => simp [digitTheta]
    | succ n ih =>
      rw [Nat.cast_succ]
      simpa [digitTheta] using ih
  have h6 : digitTheta (6 : PowerSeries R) = 0 := by simpa only [Nat.cast_ofNat] using hc 6
  have h25 : digitTheta (25 : PowerSeries R) = 0 := by simpa only [Nat.cast_ofNat] using hc 25
  have hx : digitTheta (X : PowerSeries R) = X := by simp [digitTheta]
  rw [ha, ha, digitTheta_mul, digitTheta_mul (25*X^2) W,
    digitTheta_mul 25, sq (X : PowerSeries R), digitTheta_mul X X, h6, h25, hx]
  linear_combination 25 * X^2 * W * h - (digitTheta U + 25 * X^2 * digitTheta W) * hu

end Q494


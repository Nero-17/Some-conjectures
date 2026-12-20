import Q494.DigitWPrefix
import Q494.DigitWRed
import Q494.DigitWDeriv
import Q494.DigitWRoot
import Q494.DigitWPoly

namespace Q494
open PowerSeries

set_option maxHeartbeats 1500000 in
theorem digit_W_of_dwork (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (Z FT S T : PowerSeries (ZMod (p^2)))
    (hd : (p : PowerSeries (ZMod (p^2))) *
        (digitPrefix p (franelCoeff (p^2)) * Z - digitPrefix p (logCoeff (p^2))) = 0 ∧
      PowerSeries.mk (franelCoeff (p^2)) = digitPrefix p (franelCoeff (p^2)) * FT)
    (hparam : digitTheta (X^p * (1 + (p : PowerSeries (ZMod (p^2))) * Z)) *
        PowerSeries.mk (franelCoeff (p^2)) * S =
      (p : PowerSeries (ZMod (p^2))) * (X^p * (1 + (p : PowerSeries (ZMod (p^2))) * Z)) *
        FT * T)
    (hs : digitRed p S ^ 2 = franelD X)
    (ht : digitRed p T ^ 2 = franelD (X^p))
    (hs0 : constantCoeff (digitRed p S) = 1)
    (ht0 : constantCoeff (digitRed p T) = 1) : DoubleW p := by
  have hB : digitRed p (digitPrefix p (franelCoeff (p^2)) * Z -
      digitPrefix p (logCoeff (p^2))) = 0 := digit_red_zero p _ hd.1
  rw [map_sub, map_mul, digit_red_A, digit_red_B, sub_eq_zero] at hB
  apply digit_W_poly p _ hB
  have hFT : digitRed p FT ≠ 0 := by
    intro h
    have e := congrArg (digitRed p) hd.2
    rw [map_mul, h, mul_zero] at e
    have e0 := congrArg (coeff 0) e
    simp [digitRed, coeff_map, franelCoeff] at e0
  have hS : digitRed p S ≠ 0 := by
    intro h
    simp [h] at hs0
  rw [digit_theta_T, hd.2] at hparam
  have h : digitRed p
      (X^p * (1 + (p : PowerSeries (ZMod (p^2))) * Z + digitTheta Z) *
        (digitPrefix p (franelCoeff (p^2)) * FT) * S -
       X^p * (1 + (p : PowerSeries (ZMod (p^2))) * Z) * FT * T) = 0 := by
    apply digit_red_zero
    linear_combination hparam
  have hp0 : digitRed p (p : PowerSeries (ZMod (p^2))) = 0 := digit_red_p p
  have hx : digitRed p X = X := by simp [digitRed]
  have hθ : digitRed p (digitTheta Z) = digitTheta (digitRed p Z) :=
    digit_theta_map (doubleRed p) Z
  simp only [map_sub, map_mul, map_add, map_pow, map_one, hp0, zero_mul, add_zero,
    mul_one, digit_red_A, hx, hθ, digit_root_ratio p hp _ _ hs ht hs0 ht0] at h
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero p
    (PowerSeries.X_ne_zero (R := ZMod p))) hFT) hS)
  linear_combination h

end Q494

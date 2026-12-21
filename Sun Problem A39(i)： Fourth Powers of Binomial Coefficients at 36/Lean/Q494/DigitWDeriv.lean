import Q494.DigitWTheta

namespace Q494

private theorem digit_theta_nat {R : Type*} [CommRing R] (p : ℕ) :
    digitTheta (p : PowerSeries R) = 0 := by
  induction p with
  | zero => simp [digitTheta]
  | succ n ih =>
    unfold digitTheta at *
    rw [Nat.cast_succ, map_add, mul_add, ih]
    simp

private theorem digit_theta_pow {R : Type*} [CommRing R] (p : ℕ) :
    digitTheta ((PowerSeries.X : PowerSeries R)^p) = p * (PowerSeries.X : PowerSeries R)^p := by
  induction p with
  | zero => simp [digitTheta]
  | succ n ih =>
    have hx : digitTheta (PowerSeries.X : PowerSeries R) = PowerSeries.X := by
      simp [digitTheta, PowerSeries.derivative_X]
    rw [pow_succ, digitTheta_mul, ih, hx, Nat.cast_succ]
    ring

theorem digit_theta_T {R : Type*} [CommRing R] (p : ℕ) (Z : PowerSeries R) :
    digitTheta (PowerSeries.X^p * (1 + (p : PowerSeries R)*Z)) =
      (p : PowerSeries R) * PowerSeries.X^p * (1 + (p : PowerSeries R)*Z + digitTheta Z) := by
  have hadd (f : PowerSeries R) : digitTheta (1 + f) = digitTheta f := by
    simp [digitTheta]
  rw [digitTheta_mul, digit_theta_pow, hadd, digitTheta_mul, digit_theta_nat]
  ring

theorem digit_theta_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (Z : PowerSeries R) :
    PowerSeries.map φ (digitTheta Z) = digitTheta (PowerSeries.map φ Z) := by
  ext k
  cases k with
  | zero => simp [digitTheta]
  | succ k =>
    simp [digitTheta, PowerSeries.coeff_map, PowerSeries.coeff_derivative]

end Q494

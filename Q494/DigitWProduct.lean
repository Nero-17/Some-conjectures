import Q494.DigitWTheta

namespace Q494

theorem digit_theta_power {R : Type*} [CommRing R] (V : PowerSeries R) (p : ℕ) :
    V * digitTheta (V^p) = (p : PowerSeries R) * V^p * digitTheta V := by
  induction p with
  | zero => simp [digitTheta]
  | succ n ih =>
    rw [pow_succ, digitTheta_mul, Nat.cast_succ, mul_add, ← mul_assoc, ih]
    ring

theorem digit_theta_sub {R : Type*} [CommRing R] (a b : PowerSeries R) :
    digitTheta (a-b) = digitTheta a - digitTheta b := by
  unfold digitTheta
  rw [map_sub, mul_sub]

end Q494

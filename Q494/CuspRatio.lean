import Q494.Defs

namespace Q494

variable {S : Type*} [CommRing S]

private theorem eq_of_sq_eq_of_dvd_sub {p x y : S}
    (hp : p ^ 2 = 0) (h2 : IsUnit (2 : S)) (hu : IsUnit x)
    (hd : p ∣ x - y) (hs : x ^ 2 = y ^ 2) : x = y := by
  obtain ⟨z, hz⟩ := hd
  have h : (x - y) ^ 2 = 0 := by rw [hz, mul_pow, hp, zero_mul]
  apply (h2.mul hu).mul_right_cancel
  linear_combination hs + h

/-- Lift the chosen sign of the cusp ratio across the square-zero ideal. -/
theorem cusp_ratio {p Z Cstar Fx Fy FT FT3 J Jstar R : S}
    (hp : p ^ 2 = 0)
    (hx : Fx ^ 2 = J * Fy ^ 2)
    (ht : FT ^ 2 = Jstar * (1 + 2 * p * Z * Cstar) * FT3 ^ 2)
    (hr : R ^ 2 * J = Jstar)
    (h2 : IsUnit (2 : S)) (hu : IsUnit FT) (hv : IsUnit Fy)
    (hd : p ∣ FT * Fy - R * (1 + p * Z * Cstar) * (FT3 * Fx)) :
    FT * Fy = R * (1 + p * Z * Cstar) * (FT3 * Fx) := by
  apply eq_of_sq_eq_of_dvd_sub hp h2 (hu.mul hv) hd
  have hc : (1 + p * Z * Cstar) ^ 2 = 1 + 2 * p * Z * Cstar := by
    linear_combination Z ^ 2 * Cstar ^ 2 * hp
  rw [mul_pow, mul_pow (R * _), mul_pow R, mul_pow FT3, hc, hx, ht, ← hr]
  ring

end Q494

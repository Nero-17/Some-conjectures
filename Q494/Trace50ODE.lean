import Q494.DigitWTheta

namespace Q494

theorem trace50_theta (p : ℕ) (b : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom (ZMod (p^2))) (digitTheta b) =
      digitTheta (PowerSeries.map (Int.castRingHom (ZMod (p^2))) b) := by
  unfold digitTheta
  rw [map_mul, PowerSeries.map_X]
  congr 1
  apply PowerSeries.ext
  intro n
  simp [PowerSeries.coeff_map, PowerSeries.coeff_derivative]

end Q494

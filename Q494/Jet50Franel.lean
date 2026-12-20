import Q494.DigitTraceParam

namespace Q494
open PowerSeries

set_option maxHeartbeats 2600000 in
theorem jet50_hw {p : ℕ} [Fact p.Prime] (hp : 7 < p) (s : PowerSeries ℤ)
    (hsZ : s^2 = (1-16*X)*(1+4*X)) (hcZ : constantCoeff s = 1) :
    let f := PowerSeries.mk (franelCoeff (p^2))
    let g := PowerSeries.mk (logCoeff (p^2))
    X^p ∣ (f^2 + f * digitTheta g - g * digitTheta f) *
      PowerSeries.map (Int.castRingHom (ZMod (p^2))) s - f := by
  refine digit_trace_wr p (by omega) (PowerSeries.map (Int.castRingHom (ZMod (p^2))) s) ?_ ?_
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hcZ, map_one]
  · rw [← map_pow, hsZ]
    simp only [map_mul, map_add, map_sub, map_one, map_ofNat, PowerSeries.map_X, franelD]
    ring

end Q494


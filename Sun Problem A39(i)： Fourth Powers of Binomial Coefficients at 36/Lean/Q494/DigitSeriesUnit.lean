import Q494.DigitSeriesDefs

namespace Q494

open PowerSeries

theorem digit_series_unit {R : Type*} [CommRing R] (p : ℕ) (f : ℕ → R) (hf : f 0 = 1) :
    IsUnit (digitSparse p f + digitSparse p (fun i => (i : R)*f i)) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [map_add, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [digitSparse, hf]

theorem digit_series_sq (p : ℕ) : (p : PowerSeries (ZMod (p^2)))^2 = 0 := by
  rw [← map_natCast (PowerSeries.C (R := ZMod (p^2))) p, ← map_pow,
    ← Nat.cast_pow, ZMod.natCast_self, map_zero]

end Q494

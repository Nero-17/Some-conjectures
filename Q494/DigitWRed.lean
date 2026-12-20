import Q494.DoubleJoin

namespace Q494

theorem digit_red_zero (p : ℕ) [NeZero p] (f : PowerSeries (ZMod (p^2)))
    (hf : (p : PowerSeries (ZMod (p^2))) * f = 0) :
    PowerSeries.map (doubleRed p) f = 0 := by
  rw [← map_natCast (PowerSeries.C (R := ZMod (p^2)))] at hf
  ext n
  rw [PowerSeries.coeff_map, map_zero]
  have h := congrArg (PowerSeries.coeff n) hf
  rw [PowerSeries.coeff_C_mul, map_zero] at h
  generalize PowerSeries.coeff n f = x at h ⊢
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
  have hd : p * p ∣ p * x.val := dvd_trans (dvd_of_eq (sq p).symm) h
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
  exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero (NeZero.ne p))).mp hd

theorem digit_red_p (p : ℕ) :
    PowerSeries.map (doubleRed p) (p : PowerSeries (ZMod (p^2))) = 0 := by
  rw [map_natCast, ← map_natCast (PowerSeries.C (R := ZMod p)),
    ZMod.natCast_self, map_zero]

end Q494

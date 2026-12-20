import Q494.CuspFrob

namespace Q494
open PowerSeries

theorem cusp_general_frob (p : ℕ) [Fact p.Prime] (U : PowerSeries (ZMod (p^2))) :
    (p : PowerSeries (ZMod (p^2))) ∣ PowerSeries.subst (PowerSeries.X^p) U - U^p := by
  let g := fun n => coeff n U
  have hu : U = PowerSeries.mk g := by ext n; simp [g]
  have hs := digit_series_taylor p (Fact.out : p.Prime).pos g 0 0 (by simp)
  simp only [zero_mul, add_zero, mul_one] at hs
  rw [hu, hs]
  apply cusp_dvd_red
  rw [map_sub, map_pow, sub_eq_zero]
  let f := fun n => doubleRed p (g n)
  have hm : PowerSeries.map (doubleRed p) (PowerSeries.mk g) =
      PowerSeries.mk f := by ext n; simp [coeff_map, f]
  rw [hm, ← cusp_sparse_frob]
  ext n
  by_cases hn : p ∣ n <;> simp [coeff_map, digitSparse, f, hn]

end Q494

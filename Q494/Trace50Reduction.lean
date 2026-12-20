import Q494.CuspParamInt
import Q494.DigitTraceRatFG

namespace Q494
open PowerSeries

theorem trace50_F (p : ℕ) {e : PowerSeries ℤ} (a : CuspIntData e)
    (ha : ∀ n, coeff n (PowerSeries.map (Int.castRingHom ℂ) a.F) =
      (franelFourth n : ℂ)) :
    PowerSeries.map (Int.castRingHom (ZMod (p^2))) a.F =
      PowerSeries.mk (franelCoeff (p^2)) := by
  ext n
  have h := ha n
  rw [coeff_map] at h
  have hi : coeff n a.F = franelFourth n := Int.cast_injective (α := ℂ) h
  rw [coeff_map, hi, coeff_mk]
  change (franelFourth n : ZMod (p^2)) = franelCoeff (p^2) n
  simp [franelFourth, franelCoeff]

end Q494

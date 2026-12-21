import Q494.CuspParamFinal

namespace Q494.Modular
open PowerSeries

variable {e : PowerSeries ℤ} (a : CuspIntData e)
    (ha : ∀ n, coeff n (PowerSeries.map (Int.castRingHom ℂ) a.F) = (franelFourth n : ℂ))

include ha

theorem eta50_franel_series : a.F = PowerSeries.mk franelFourth := by
  ext n
  rw [coeff_mk]
  have h := ha n
  rw [coeff_map] at h
  change ((coeff n a.F : ℤ) : ℂ) = (franelFourth n : ℂ) at h
  exact_mod_cast h

theorem eta50_hparamZ :
    digitTheta (X*a.B) = X*a.B * subst (X*a.B) (PowerSeries.mk franelFourth) *
      subst (X*a.B) a.S := by
  rw [← eta50_franel_series a ha]
  exact a.hdelta

theorem eta50_huZ :
    a.B * (1 - digitTheta e * subst (X*a.B) a.W) =
      a.B * subst (X*a.B) (PowerSeries.mk franelFourth) := by
  rw [← eta50_franel_series a ha, a.hf]

end Q494.Modular

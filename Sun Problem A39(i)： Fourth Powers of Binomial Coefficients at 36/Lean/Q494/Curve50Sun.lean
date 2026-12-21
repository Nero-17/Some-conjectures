import Q494.CurveJetCast

namespace Q494.CurveJet
open PowerSeries

theorem sun_integral_coeff (F : PowerSeries ℤ)
    (h : ∀ n, coeff n (PowerSeries.map (Int.castRingHom ℂ) F) = (franelFourth n : ℂ)) :
    F = PowerSeries.mk franelFourth := by
  ext n
  rw [coeff_mk]
  have hn := h n
  rw [coeff_map] at hn
  change (↑(coeff n F) : ℂ) = (franelFourth n : ℂ) at hn
  exact_mod_cast hn

theorem sun_reduced_coeff (m : ℕ) (F : PowerSeries ℤ)
    (h : ∀ n, coeff n (PowerSeries.map (Int.castRingHom ℂ) F) = (franelFourth n : ℂ)) :
    PowerSeries.map (Int.castRingHom (ZMod m)) F = PowerSeries.mk (franelCoeff m) := by
  rw [sun_integral_coeff F h]
  ext n
  rw [coeff_map, coeff_mk, coeff_mk]
  change (↑(franelFourth n) : ZMod m) = franelCoeff m n
  simp [franelFourth, franelCoeff]

end Q494.CurveJet

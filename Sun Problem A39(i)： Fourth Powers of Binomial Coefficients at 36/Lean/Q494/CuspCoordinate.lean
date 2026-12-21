import Q494.CuspJoin
import Q494.CuspDen

namespace Q494
open PowerSeries

theorem cusp_dwork_coordinate (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (P V M E Z : PowerSeries (ZMod (p^2)))
    (hv : constantCoeff V = 1) (hdeg : ∀ k, p ≤ k → coeff k P = 0)
    (hV : V ^ p * (1 + (p : PowerSeries (ZMod (p^2))) * Z) =
      subst (X ^ p * (1 + (p : PowerSeries (ZMod (p^2))) * Z)) V)
    (htrace : P * (V ^ p * ((1 + (p : PowerSeries (ZMod (p^2))) * Z) *
      subst (X ^ p * (1 + (p : PowerSeries (ZMod (p^2))) * Z))
        (PowerSeries.mk (franelCoeff (p^2))))) =
      PowerSeries.mk (franelCoeff (p^2)) * V ^ p + (p : PowerSeries (ZMod (p^2))) ^ 3 * E)
    (hexp : ∀ U : PowerSeries (ZMod (p^2)),
      PowerSeries.mk (franelCoeff (p^2)) * U = PowerSeries.mk (logCoeff (p^2)) →
      V ^ p = (∑ k ∈ Finset.range p,
        (-(p : PowerSeries (ZMod (p^2))) * U) ^ k *
        C ((k.factorial : ZMod (p ^ 2))⁻¹)) + X ^ p * M) :
    (p : PowerSeries (ZMod (p^2))) *
      (digitPrefix p (franelCoeff (p^2)) * Z - digitPrefix p (logCoeff (p^2))) = 0 ∧
    PowerSeries.mk (franelCoeff (p^2)) =
      digitPrefix p (franelCoeff (p^2)) *
        subst (X ^ p * (1 + (p : PowerSeries (ZMod (p^2))) * Z))
          (PowerSeries.mk (franelCoeff (p^2))) := by
  have hf : constantCoeff (PowerSeries.mk (franelCoeff (p^2))) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp [franelCoeff]
  have fu : IsUnit (PowerSeries.mk (franelCoeff (p^2))) := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hf]; exact isUnit_one)
  have vu : IsUnit V := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hv]; exact isUnit_one)
  obtain ⟨U, hU⟩ := (show PowerSeries.mk (franelCoeff (p^2)) ∣
    PowerSeries.mk (logCoeff (p^2)) from fu.dvd)
  obtain ⟨L, hL⟩ := cusp_denominator (p := p) (by omega) _ _ _ hv hf hV
  exact cusp_franel_dwork p hp P V U L M 0 E Z _ rfl vu hdeg htrace hL
    (hexp U hU.symm) (by rw [mul_zero, add_zero]; exact hU.symm)

end Q494


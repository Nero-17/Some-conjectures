import Q494.CuspCoordinate
import Q494.DigitWJoin
import Q494.DigitWParam
import Q494.DigitWSubst

namespace Q494
open PowerSeries

set_option maxHeartbeats 1500000 in
theorem digit_W_coordinate (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (P V M E Z S : PowerSeries (ZMod (p^2)))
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
        C ((k.factorial : ZMod (p ^ 2))⁻¹)) + X ^ p * M)
    (hs : S^2 = franelD X) (hs0 : constantCoeff S = 1)
    (hparam : (V - digitTheta V) * PowerSeries.mk (franelCoeff (p^2)) * S = V) :
    DoubleW p := by
  have hd := cusp_dwork_coordinate p hp P V M E Z hv hdeg hV htrace hexp
  have hr := digit_subst_root p (by omega) S Z hs hs0
  have h := digit_param p (by omega) V _ _ S hv hV hparam
  refine digit_W_of_dwork p hp Z _ S _ hd h ?_ hr.1 ?_ hr.2
  · rw [← map_pow, hs]
    have hx : digitRed p X = X := PowerSeries.map_X _
    simp only [franelD, map_sub, map_one, map_mul, map_ofNat, map_pow, hx]
  · rw [← coeff_zero_eq_constantCoeff_apply, digitRed, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hs0, map_one]

end Q494

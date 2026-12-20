import Q494.CuspReduce
import Q494.CuspTraceCoordinate
import Q494.CuspExpLog

namespace Q494
open PowerSeries

set_option maxHeartbeats 1200000 in
theorem cusp_integral_dwork (p : ℕ) [Fact p.Prime] (hp : 2 < p) (a : ℕ → ℂ)
    (b u v w : PowerSeries ℤ) (hb : constantCoeff b = 1)
    (h : (∑ i ∈ Finset.range p,
      C (a i) * (X * PowerSeries.map (Int.castRingHom ℂ) b)^i) =
      PowerSeries.map (Int.castRingHom ℂ)
        (b^(p-1) * (u*v + (p : PowerSeries ℤ)^3 * X^p * u * w)))
    (B : PowerSeries (ZMod (p^2)))
    (hB : PowerSeries.map (Int.castRingHom (ZMod (p^2))) b = B)
    (hu : PowerSeries.map (Int.castRingHom (ZMod (p^2))) u =
      B * subst (X*B) (PowerSeries.mk (franelCoeff (p^2))))
    (hv : PowerSeries.map (Int.castRingHom (ZMod (p^2))) v *
      subst (X^p) (B * subst (X*B) (PowerSeries.mk (franelCoeff (p^2)))) = 1)
    (hlog : ∀ Q : PowerSeries (ZMod (p^2)), constantCoeff Q = 0 →
      subst Q (X*B) = X → subst (X*B) Q = X →
      X^p ∣ (PowerSeries.mk (franelCoeff (p^2)))^2 * digitTheta (subst Q B) +
        subst Q B * (PowerSeries.mk (franelCoeff (p^2)) * digitTheta (PowerSeries.mk (logCoeff (p^2))) -
        PowerSeries.mk (logCoeff (p^2)) * digitTheta (PowerSeries.mk (franelCoeff (p^2))))) :
    ∃ Q Z : PowerSeries (ZMod (p^2)), constantCoeff Q = 0 ∧ subst Q (X*B) = X ∧
      subst (X*B) Q = X ∧ subst (Q^p) (X*B) = X^p * (1 + (p : PowerSeries (ZMod (p^2))) * Z) ∧
      (p : PowerSeries (ZMod (p^2))) *
        (digitPrefix p (franelCoeff (p^2)) * Z - digitPrefix p (logCoeff (p^2))) = 0 ∧
      PowerSeries.mk (franelCoeff (p^2)) =
        digitPrefix p (franelCoeff (p^2)) *
          subst (X ^ p * (1 + (p : PowerSeries (ZMod (p^2))) * Z))
            (PowerSeries.mk (franelCoeff (p^2))) := by
  obtain ⟨P,hdeg,ht⟩ := cusp_reduce_trace p (by omega) a b u v w hb h B _ hB hu hv
  have hb0 : constantCoeff B = 1 := by
    rw [← hB, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hb, map_one]
  obtain ⟨Q,V,Z,hq,hqt,htq,hv0,he,_,hT,hV,htrace⟩ :=
    cusp_trace_coordinate p B P (PowerSeries.mk (franelCoeff (p^2))) 0 hb0
      (by rw [mul_zero,add_zero]; exact ht)
  obtain ⟨M,hexp⟩ := cusp_franel_exp_log p V hv0 (by rw [he]; exact hlog Q hq hqt htq)
  exact ⟨Q,Z,hq,hqt,htq,hT,cusp_dwork_coordinate p hp P V M _ Z hv0 hdeg hV htrace hexp⟩

end Q494

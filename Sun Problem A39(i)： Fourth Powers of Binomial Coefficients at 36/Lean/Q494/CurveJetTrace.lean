import Q494.CuspData
import Q494.CuspParam
import Q494.LocalParamLaurent
import Q494.CurveJetLaurent


namespace Q494.CurveJet
open PowerSeries Q494.Newton Q494.CurveValue
set_option synthInstance.maxHeartbeats 300000

set_option maxHeartbeats 3500000 in
theorem from_parameter_and_trace (p : ℕ) [Fact p.Prime] (hp : 7 < p) (a : ℕ → ℂ)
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
        PowerSeries.mk (logCoeff (p^2)) * digitTheta (PowerSeries.mk (franelCoeff (p^2)))))
    (S : PowerSeries (ZMod (p^2))) (hs : S^2 = (1-16*X)*(1+4*X))
    (hs0 : constantCoeff S = 1)
    (hparam : digitTheta (X*B) = X*B * subst (X*B) (PowerSeries.mk (franelCoeff (p^2))) *
      subst (X*B) S)
    (hphi : ∀ U V : LaurentSeries (ZMod (p^2)), ((X*B : PowerSeries (ZMod (p^2))) :
      LaurentSeries (ZMod (p^2))) * U = 1 →
      ((subst (X^3) (X*B) : PowerSeries (ZMod (p^2))) : LaurentSeries (ZMod (p^2))) * V = 1 →
        phi U V = 0) :
    DoubleW p ∧ WeightedJet p := by
  have hb0 : constantCoeff B = 1 := by
    rw [← hB, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hb, map_one]
  have ht : constantCoeff (X*B) = 0 := by simp
  obtain ⟨d,Q,hq,hqt,htq,he,hT⟩ :=
    cusp_data_of_integral p (by omega) a b u v w hb h B hB hu hv hlog
  constructor
  · refine double_from_data p hp d S ?_ hs0 ?_
    · rw [hs, franelD]; ring
    · rw [he]
      exact cusp_param_inverse B Q _ S hb0 hq hqt htq hparam
  · obtain ⟨U,V,hU,hx,hy⟩ := param_coordinates (X*B) B rfl hb0
    have hrel := hphi U V hx hy
    exact local_from_laurent p hp d (X*B) Q ht hq htq hT U V hU hrel hx hy
      (param_laurent _ _ ht hx hy hrel (cusp_param_square _ _ S ht hs hparam))

end Q494.CurveJet

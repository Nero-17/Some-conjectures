import Q494.DigitTraceReduce
import Q494.DigitTraceData
import Q494.CurveJetProof

namespace Q494.CurveJet
open PowerSeries

set_option maxHeartbeats 1200000 in
theorem digit_trace_integral (p : ℕ) [Fact p.Prime] (hp : 2 < p) (a : ℕ → ℂ)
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
    ∃ c : ℕ → ℤ, (∀ n < p, (c n : ℂ) = a n) ∧
      (∀ n < p, (c n : ZMod (p^2)) =
        franelCoeff (p^2) n - (p : ZMod (p^2))*logCoeff (p^2) n) ∧
      ∃ (d : CuspData p) (Q : PowerSeries (ZMod (p^2))), constantCoeff Q = 0 ∧
      subst Q (X*B) = X ∧ subst (X*B) Q = X ∧ d.V = subst Q B ∧
      subst (Q^p) (X*B) = X^p * (1 + (p : PowerSeries (ZMod (p^2))) * d.Z) := by
  obtain ⟨c,hc,P,hcoeff,hdeg,ht⟩ := digit_trace_reduce p (by omega) a b u v w hb h B _ hB hu hv
  have hb0 : constantCoeff B = 1 := by
    rw [← hB, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hb, map_one]
  obtain ⟨Q,V,Z,hq,hqt,htq,hv0,he,_,hT,hV,htrace⟩ :=
    cusp_trace_coordinate p B P (PowerSeries.mk (franelCoeff (p^2))) 0 hb0
      (by rw [mul_zero,add_zero]; exact ht)
  obtain ⟨M,hexp⟩ := cusp_franel_exp_log p V hv0 (by rw [he]; exact hlog Q hq hqt htq)
  let d : CuspData p := ⟨P,V,M,subst Q 0,Z,hv0,hdeg,hV,htrace,hexp⟩
  refine ⟨c,hc,?_,d,Q,hq,hqt,htq,he,hT⟩
  intro n hn
  rw [← hcoeff n hn]
  exact digit_trace_data p hp d n hn

end Q494.CurveJet


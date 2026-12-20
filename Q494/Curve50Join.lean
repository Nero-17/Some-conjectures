import Q494.Curve50Local
import Q494.Curve50Cusp
import Q494.Trace50Data

namespace Q494.Eta.XCert
open PowerSeries Q494.CurveJet

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4000000

theorem curve50_weighted (p : ℕ) [Fact p.Prime] (hp : 7 < p)
    {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord)
    {e : PowerSeries ℤ} (a : CuspIntData e) (hbi : a.B * integralX = 1)
    (ha : ∀ n, coeff n (PowerSeries.map (Int.castRingHom ℂ) a.F) = (franelFourth n : ℂ))
    (A : ℕ → ℂ) (v w : PowerSeries ℤ)
    (htrace : (∑ i ∈ Finset.range p, C (A i) * (X * PowerSeries.map (Int.castRingHom ℂ) a.B)^i) =
      PowerSeries.map (Int.castRingHom ℂ) (a.B^(p-1) * ((a.B * subst (X*a.B) a.F)*v +
        (p : PowerSeries ℤ)^3 * X^p * (a.B * subst (X*a.B) a.F) * w)))
    (hv : v * subst (X^p) (a.B * subst (X*a.B) a.F) = 1) : WeightedJet p := by
  obtain ⟨_,hu,hv',hs,hsq,hparam⟩ := Q494.trace50_data p (by omega) a ha v hv
  let B := PowerSeries.map (Int.castRingHom (ZMod (p^2))) a.B
  let S := PowerSeries.map (Int.castRingHom (ZMod (p^2))) a.S
  have hs' : S^2 = (1-16*X)*(1+4*X) := by
    change S^2 = franelD X at hsq
    rw [hsq, franelD]
    ring
  obtain ⟨d,Q,hq,_,htq,_,hT⟩ := curve50_cusp p (by omega) A a.B
    (a.B * subst (X*a.B) a.F) v w a.b0 htrace B rfl hu hv' S hs hs' hparam
  exact weightedJet_closed p hp d h a.B a.b0 hbi B rfl Q hq htq hT S hs' hparam

end Q494.Eta.XCert

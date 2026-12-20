import Q494.CurveJetLaurent
import Q494.Curve50Cusp
import Q494.Trace50Data

namespace Q494
open PowerSeries Q494.CurveJet

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4000000

theorem jet50_from_trace (p : ℕ) [Fact p.Prime] (hp : 7 < p)
    {e : PowerSeries ℤ} (a : CuspIntData e)
    (ha : ∀ n, coeff n (PowerSeries.map (Int.castRingHom ℂ) a.F) = (franelFourth n : ℂ))
    (A : ℕ → ℂ) (v w : PowerSeries ℤ)
    (htrace : (∑ i ∈ Finset.range p, C (A i) * (X * PowerSeries.map (Int.castRingHom ℂ) a.B)^i) =
      PowerSeries.map (Int.castRingHom ℂ) (a.B^(p-1) * ((a.B * subst (X*a.B) a.F)*v +
        (p : PowerSeries ℤ)^3 * X^p * (a.B * subst (X*a.B) a.F) * w)))
    (hv : v * subst (X^p) (a.B * subst (X*a.B) a.F) = 1) : DoubleW p := by
  obtain ⟨hb,hu,hv',hs,hsq,hparam⟩ := Q494.trace50_data p (by omega) a ha v hv
  let B := PowerSeries.map (Int.castRingHom (ZMod (p^2))) a.B
  let S := PowerSeries.map (Int.castRingHom (ZMod (p^2))) a.S
  have hs' : S^2 = (1-16*X)*(1+4*X) := by
    change S^2 = franelD X at hsq
    rw [hsq, franelD]
    ring
  obtain ⟨d,Q,hq,hqt,htq,he,_⟩ := curve50_cusp p (by omega) A a.B
    (a.B * subst (X*a.B) a.F) v w a.b0 htrace B rfl hu hv' S hs hs' hparam
  refine double_from_data p hp d S hsq hs ?_
  rw [he]
  exact cusp_param_inverse B Q _ S hb hq hqt htq hparam

end Q494


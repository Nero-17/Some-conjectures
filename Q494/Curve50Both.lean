import Q494.Curve50Join
import Q494.Curve50Eta
import Q494.Jet50Join
import Q494.Curve50Local
import Q494.Curve50Cusp
import Q494.Trace50Data

namespace Q494.Eta.XCert
open PowerSeries Q494.CurveJet

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4000000

theorem curve50_both (p : ℕ) [Fact p.Prime] (hp : 7 < p)
    {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord)
    {e : PowerSeries ℤ} (a : CuspIntData e) (he : e * etaB = etaA)
    (ha : ∀ n, coeff n (PowerSeries.map (Int.castRingHom ℂ) a.F) = (franelFourth n : ℂ))
    (A : ℕ → ℂ) (v w : PowerSeries ℤ)
    (htrace : (∑ i ∈ Finset.range p, C (A i) * (X * PowerSeries.map (Int.castRingHom ℂ) a.B)^i) =
      PowerSeries.map (Int.castRingHom ℂ) (a.B^(p-1) * ((a.B * subst (X*a.B) a.F)*v +
        (p : PowerSeries ℤ)^3 * X^p * (a.B * subst (X*a.B) a.F) * w)))
    (hv : v * subst (X^p) (a.B * subst (X*a.B) a.F) = 1) : DoubleW p ∧ WeightedJet p := by
  exact ⟨Q494.jet50_from_trace p hp a ha A v w htrace hv,
    curve50_weighted p hp h a (curve50_eta_inverse a he) ha A v w htrace hv⟩

end Q494.Eta.XCert

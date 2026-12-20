import Q494.DigitTraceIntegral
import Q494.DigitTraceParam

namespace Q494.CurveJet
open PowerSeries

set_option maxHeartbeats 1200000 in
theorem digit_trace_from_param (p : ℕ) [Fact p.Prime] (hp : 2 < p) (a : ℕ → ℂ)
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
    (S : PowerSeries (ZMod (p^2))) (hs : constantCoeff S = 1) (hsq : S^2 = franelD X)
    (hparam : digitTheta (X*B) = X*B * subst (X*B) (PowerSeries.mk (franelCoeff (p^2))) *
      subst (X*B) S) :
    ∃ c : ℕ → ℤ, (∀ n < p, (c n : ℂ) = a n) ∧
      (∀ n < p, (c n : ZMod (p^2)) =
        franelCoeff (p^2) n - (p : ZMod (p^2))*logCoeff (p^2) n) ∧
      ∃ (d : CuspData p) (Q : PowerSeries (ZMod (p^2))), constantCoeff Q = 0 ∧
      subst Q (X*B) = X ∧ subst (X*B) Q = X ∧ d.V = subst Q B ∧
      subst (Q^p) (X*B) = X^p * (1 + (p : PowerSeries (ZMod (p^2))) * d.Z) := by
  have hb0 : constantCoeff B = 1 := by
    rw [← hB, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hb, map_one]
  exact digit_trace_integral p hp a b u v w hb h B hB hu hv
    (digit_trace_hlog p hp B S hb0 hs hsq hparam)

end Q494.CurveJet

import Q494.DigitTraceIntegral
import Q494.DigitTraceEval
import Q494.ModularLaurentFinal

namespace Q494.Modular
open Polynomial

set_option maxHeartbeats 1600000 in
theorem split_from_complex_trace {p : ℕ} [Fact p.Prime] (h : 7 < p)
    (H : ℂ → ℂ) (hh : H (cmRadical/10) ≠ 0) (hs : cmSignLaw p H)
    (N : ℕ → ℕ) (a : ℕ → ℕ → ℂ)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)
    (r u v t : PowerSeries ℤ) (ht : PowerSeries.constantCoeff t = 1)
    (A : ℕ → ℂ) (w : PowerSeries ℤ)
    (htrace : (∑ i ∈ Finset.range p,
      PowerSeries.C (A i) * (PowerSeries.X * PowerSeries.map (Int.castRingHom ℂ) t)^i) =
      PowerSeries.map (Int.castRingHom ℂ)
        (t^(p-1) * (u*v + (p : PowerSeries ℤ)^3 * PowerSeries.X^p * u * w)))
    (B : PowerSeries (ZMod (p^2)))
    (hB : PowerSeries.map (Int.castRingHom (ZMod (p^2))) t = B)
    (hu : PowerSeries.map (Int.castRingHom (ZMod (p^2))) u =
      B * PowerSeries.subst (PowerSeries.X*B) (PowerSeries.mk (franelCoeff (p^2))))
    (hv : PowerSeries.map (Int.castRingHom (ZMod (p^2))) v *
      PowerSeries.subst (PowerSeries.X^p) (B * PowerSeries.subst (PowerSeries.X*B) (PowerSeries.mk (franelCoeff (p^2)))) = 1)
    (hlog : ∀ Q : PowerSeries (ZMod (p^2)), PowerSeries.constantCoeff Q = 0 →
      PowerSeries.subst Q (PowerSeries.X*B) = PowerSeries.X → PowerSeries.subst (PowerSeries.X*B) Q = PowerSeries.X →
      PowerSeries.X^p ∣ (PowerSeries.mk (franelCoeff (p^2)))^2 * digitTheta (PowerSeries.subst Q B) +
        PowerSeries.subst Q B * (PowerSeries.mk (franelCoeff (p^2)) * digitTheta (PowerSeries.mk (logCoeff (p^2))) -
        PowerSeries.mk (logCoeff (p^2)) * digitTheta (PowerSeries.mk (franelCoeff (p^2)))))
    (P : Polynomial (PowerSeries ℤ))
    (hrot : (∏ i ∈ Finset.range p, (1 - C (regularRotation p ζ r i) * X)) =
      P.map (traceAtPowerHom (by omega : 0 < p)))
    (h0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℂ)^p) = 0)
    (hexp : ∀ j < p, let f := traceAtPowerHom (by omega : 0 < p)
            cuspSubst (PowerSeries.X^p) h0 (∑ i ∈ Finset.range (N j),
              PowerSeries.C (a j i) * (PowerSeries.X * PowerSeries.map (Int.castRingHom ℂ) t)^i) =
              (f t)^(p-1) * ((C (f (PowerSeries.X^(p-1))) -
                C (f (u*v)) * X) *
                (∏ i ∈ Finset.range p, (1 - C (f ((p : PowerSeries ℤ)^2*u) *
                  regularRotation p ζ r i) * X))).coeff (p+1-j))
    (he : (∏ i : Option (ZMod p), (X - C (traceRoot p H (hecke p i) (cmRadical/10)))) =
      X^(p+1) - C ((36 : ℂ)^(p-1) * (∑ n ∈ Finset.range p, A n * ((36 : ℂ)⁻¹)^n)) * X^p +
      ∑ i ∈ Finset.range p, C ((36 : ℂ)^(p-1) *
        (∑ n ∈ Finset.range (N i), a i n * ((36 : ℂ)⁻¹)^n)) * X^i) :
    ∃ t a, SplitHeckeInput p t a := by
  obtain ⟨c,hc,hb,_⟩ := CurveJet.digit_trace_integral p (by omega) A t u v w ht htrace B hB hu hv hlog
  rw [← digit_trace_eval p A c hc] at he
  exact split_from_cusp_expansions h H hh hs c hb N a hz r u v t ht P hrot h0 hexp he

end Q494.Modular

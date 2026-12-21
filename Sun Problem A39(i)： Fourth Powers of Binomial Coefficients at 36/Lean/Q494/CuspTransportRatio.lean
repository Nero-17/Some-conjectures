import Q494.CuspTransportCorrected
import Q494.CuspTaylor
namespace Q494
open PowerSeries Q494.CuspTaylor Q494.Newton Q494.CurveValue

theorem cusp_transport_complete_ratio (p : ℕ) [Fact p.Prime] (hp : 2 < p)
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
        C ((k.factorial : ZMod (p ^ 2))⁻¹)) + X ^ p * M)
    (t : PowerSeries (ZMod (p^2))) (ht : constantCoeff t = 0)
    {S : Type*} [CommRing S] (ι : PowerSeries (ZMod (p^2)) →+* S)
    (J Js invJp half Cs : S) (hvJ : J ^ p * invJp = 1) (hh : 2 * half = 1)
    (hJ : ι (cuspSubst t ht (PowerSeries.mk (franelCoeff (p^2)))) ^ 2 =
      J * ι (cuspSubstThree t ht (PowerSeries.mk (franelCoeff (p^2)))) ^ 2)
    (Xs Ys W v Jt : S)
    (hvY : phiY Xs Ys * v = 1) (hcurve : phi Xs Ys = 0)
    (hw : (p : S) ∣ W - Ys)
    (hlift : phi (Xs + (p : S) * ι (cuspSubst t ht Z) * (-Xs)) W = 0)
    (hu : IsUnit (jacDen (Xs + (p : S) * ι (cuspSubst t ht Z) * (-Xs)) W))
    (hjs : Js * jacDen Xs Ys = 9 * jacDen Ys Xs)
    (hjt : Jt * jacDen (Xs + (p : S) * ι (cuspSubst t ht Z) * (-Xs)) W =
      9 * jacDen W (Xs + (p : S) * ι (cuspSubst t ht Z) * (-Xs)))
    (hc : 2 * Js * Cs * jacDen Xs Ys + Js * dDen Xs Ys (-Xs) (Xs * phiY Ys Xs * v) =
      9 * dDen Ys Xs (Xs * phiY Ys Xs * v) (-Xs))
    (hJs : ∀ FT : PowerSeries (ZMod (p^2)),
      FT = subst (X ^ p * (1 + (p : PowerSeries (ZMod (p^2))) * Z))
        (PowerSeries.mk (franelCoeff (p^2))) →
      ι (cuspSubst t ht FT) ^ 2 =
        Jt * ι (cuspSubstThree t ht FT) ^ 2)
    :
    ι (cuspSubstThree t ht (digitPrefix p (franelCoeff (p^2)))) =
      Eta.correctedRatio p J Js invJp half * (ι (cuspSubst t ht (digitPrefix p (franelCoeff (p^2)))) +
        (p : S) * Cs * ι (cuspSubst t ht (digitPrefix p (logCoeff (p^2))))) := by
  have hp2 : (p : S) ^ 2 = 0 := by
    simpa only [map_pow, map_natCast, map_zero] using congrArg ι (digit_series_sq p)
  have he := j_taylor hp2 hvY hcurve hw hlift hu hjs hjt hc
  rw [he] at hJs
  exact cusp_transport_corrected p hp P V M E Z hv hdeg hV htrace hexp t ht ι
    J Js invJp half Cs hvJ hh hJ hJs

end Q494


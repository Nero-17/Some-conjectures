import Q494.CuspCorrected
import Q494.CuspTransport
namespace Q494
open PowerSeries Eta

theorem cusp_transport_corrected (p : ℕ) [Fact p.Prime] (hp : 2 < p)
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
    (hJs : ∀ FT : PowerSeries (ZMod (p^2)),
      FT = subst (X ^ p * (1 + (p : PowerSeries (ZMod (p^2))) * Z))
        (PowerSeries.mk (franelCoeff (p^2))) →
      ι (cuspSubst t ht FT) ^ 2 =
        Js * (1 + 2 * (p : S) * ι (cuspSubst t ht Z) * Cs) * ι (cuspSubstThree t ht FT) ^ 2)
    :
    ι (cuspSubstThree t ht (digitPrefix p (franelCoeff (p^2)))) =
      correctedRatio p J Js invJp half * (ι (cuspSubst t ht (digitPrefix p (franelCoeff (p^2)))) +
        (p : S) * Cs * ι (cuspSubst t ht (digitPrefix p (logCoeff (p^2))))) := by
  have hp2 : (p : S) ^ 2 = 0 := by
    simpa only [map_pow, map_natCast, map_zero] using congrArg ι (digit_series_sq p)
  have h2 : IsUnit (2 : S) := IsUnit.of_mul_eq_one half hh
  have hodd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hm (f : PowerSeries (ZMod (p^2)) →+* PowerSeries (ZMod (p^2))) :
      (p : S) ∣ ι (f (subst (X ^ p * (1 + (p : PowerSeries (ZMod (p^2))) * Z))
        (PowerSeries.mk (franelCoeff (p^2))))) - ι (f (PowerSeries.mk (franelCoeff (p^2)))) ^ p := by
    obtain ⟨d, hd⟩ := cusp_frob p Z
    exact ⟨ι (f d), by simpa only [map_sub, map_pow, map_mul, map_natCast] using congrArg ι (congrArg f hd)⟩
  have hu := ((cusp_shift_units (p := p) (by omega) Z).1.map (cuspSubstThree t ht)).map ι
  have hd := cusp_star_mod p hu hJ (hJs _ rfl) (hm (cuspSubst t ht)) (hm (cuspSubstThree t ht))
  obtain ⟨hr, hs⟩ := cusp_corrected_inputs p hodd hp2 hvJ hh hd
  exact cusp_transport_coordinate p hp P V M E Z hv hdeg hV htrace hexp t ht ι
    J Js _ Cs h2 hJ hJs hr hs

end Q494


import Q494.CuspPair
import Q494.CuspSubst
import Q494.CuspFrob
namespace Q494
open PowerSeries

theorem cusp_transport_coordinate (p : ℕ) [Fact p.Prime] (hp : 2 < p)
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
    (J Js R Cs : S) (h2 : IsUnit (2 : S))
    (hJ : ι (cuspSubst t ht (PowerSeries.mk (franelCoeff (p^2)))) ^ 2 =
      J * ι (cuspSubstThree t ht (PowerSeries.mk (franelCoeff (p^2)))) ^ 2)
    (hJs : ∀ FT : PowerSeries (ZMod (p^2)),
      FT = subst (X ^ p * (1 + (p : PowerSeries (ZMod (p^2))) * Z))
        (PowerSeries.mk (franelCoeff (p^2))) →
      ι (cuspSubst t ht FT) ^ 2 =
        Js * (1 + 2 * (p : S) * ι (cuspSubst t ht Z) * Cs) * ι (cuspSubstThree t ht FT) ^ 2)
    (hr : R ^ 2 * J = Js) (hs : (p : S) ∣ R - J ^ ((p - 1) / 2)) :
    ι (cuspSubstThree t ht (digitPrefix p (franelCoeff (p^2)))) =
      R * (ι (cuspSubst t ht (digitPrefix p (franelCoeff (p^2)))) +
        (p : S) * Cs * ι (cuspSubst t ht (digitPrefix p (logCoeff (p^2))))) := by
  have hd := cusp_dwork_coordinate p hp P V M E Z hv hdeg hV htrace hexp
  have hu := cusp_shift_units (p := p) (by omega) Z
  have ho : 2 * ((p - 1) / 2) + 1 = p := by
    have hodd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    obtain ⟨k, hk⟩ := hodd
    omega
  exact cusp_transport_pair (ι.comp (cuspSubst t ht)) (ι.comp (cuspSubstThree t ht))
    ho (digit_series_sq p) h2 hu.1 hu.2 hd (cusp_frob p Z) hJ (hJs _ rfl) hr hs

end Q494

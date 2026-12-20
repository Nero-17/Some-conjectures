import Q494.ModularHeckeExpansion
import Q494.ModularHeckeTrace

namespace Q494.Modular
open Polynomial

variable {D S : Type*} [CommRing D] [CommRing S]
set_option maxHeartbeats 1600000 in
theorem split_from_hecke_functions {p : ℕ} [Fact p.Prime] (h : 7 < p)
    (H : ℂ → ℂ) (hh : H (cmRadical/10) ≠ 0) (hs : cmSignLaw p H)
    (N : ℕ → ℕ) (a : ℕ → ℕ → ℂ)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)
    (r u v t : PowerSeries ℤ) (ht : PowerSeries.constantCoeff t = 1)
    (A : ℕ → ℂ)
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

    (c : ℂ →+* D) (T : D) (roots : Option (ZMod p) → D)
    (F : D →+* S) (G : PowerSeries ℂ →+* S) (hg : Function.Injective G)
    (hc : ∀ x, F (c x) = G (PowerSeries.C x))
    (hT : F T = G (traceAtPowerHom (Fact.out : p.Prime).pos (PowerSeries.X * t)))
    (hinf : G (traceAtPowerHom (Fact.out : p.Prime).pos (PowerSeries.X^(p-1))) *
      F (roots none) = G (traceAtPowerHom (Fact.out : p.Prime).pos (u*v)))
    (hfin : ∀ i, F (roots (some i)) =
      G (traceAtPowerHom (Fact.out : p.Prime).pos ((p : PowerSeries ℤ)^2*u) *
        regularRotation p ζ r i.val))
    (htr : T^(p-1)*(∑ i, roots i) = ∑ n ∈ Finset.range p, c (A n)*T^n)
    (hlow : ∀ j < p, T^(p-1) * (∏ i, (X - C (roots i))).coeff j =
      ∑ i ∈ Finset.range (N j), c (a j i) * T^i)
    (ev : D →+* ℂ) (hevc : ∀ x, ev (c x) = x) (hevt : ev T = (36 : ℂ)⁻¹)
    (hevr : ∀ i, ev (roots i) = traceRoot p H (hecke p i) (cmRadical/10)) :
    ∃ t a, SplitHeckeInput p t a := by
  have htq := hecke_cusp_trace r u v t A hz h0 c T roots F G hg hc hT hinf hfin htr
  refine split_from_complex_trace h H hh hs N a hz r u v t ht A (traceExtract p r)
    htq B hB hu hv hlog P hrot h0
    (hecke_cusp_low r u v t N a h0 c T roots F G hg hc hT hinf hfin hlow) ?_
  apply cm_complex_product _ A N a (ev T) hevt
  · have e := congrArg ev htr
    simpa only [map_mul, map_pow, map_sum, hevc, hevr] using e
  · intro j hj
    have e := congrArg ev (hlow j hj)
    rw [map_mul, map_pow, product_coeff_map] at e
    simpa only [map_sum, map_mul, map_pow, hevc, hevr] using e

end Q494.Modular

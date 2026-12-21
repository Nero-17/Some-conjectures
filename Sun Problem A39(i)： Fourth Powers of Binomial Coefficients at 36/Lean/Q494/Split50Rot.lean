import Q494.ModularHeckeFinal
import Q494.ModularHrot
import Q494.ModularQParam
namespace Q494.Modular
open Polynomial

variable {D S : Type*} [CommRing D] [CommRing S]
set_option maxHeartbeats 1600000 in
theorem split_from_hecke_functions_qparam {p : ℕ} [Fact p.Prime] (h : 7 < p)
    (H : ℂ → ℂ) (hh : H (cmRadical/10) ≠ 0) (hs : cmSignLaw p H)
    (N : ℕ → ℕ) (a : ℕ → ℕ → ℂ)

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
    (c : ℂ →+* D) (T : D) (roots : Option (ZMod p) → D)
    (F : D →+* S) (G : PowerSeries ℂ →+* S) (hg : Function.Injective G)
    (hc : ∀ x, F (c x) = G (PowerSeries.C x))
    (hT : F T = G (traceAtPowerHom (Fact.out : p.Prime).pos (PowerSeries.X * t)))
    (hinf : G (traceAtPowerHom (Fact.out : p.Prime).pos (PowerSeries.X^(p-1))) *
      F (roots none) = G (traceAtPowerHom (Fact.out : p.Prime).pos (u*v)))
    (hfin : ∀ i, F (roots (some i)) =
      G (traceAtPowerHom (Fact.out : p.Prime).pos ((p : PowerSeries ℤ)^2*u) *
        regularRotation p (Function.Periodic.qParam 1 (1 / p)) r i.val))
    (htr : T^(p-1)*(∑ i, roots i) = ∑ n ∈ Finset.range p, c (A n)*T^n)
    (hlow : ∀ j < p, T^(p-1) * (∏ i, (X - C (roots i))).coeff j =
      ∑ i ∈ Finset.range (N j), c (a j i) * T^i)
    (ev : D →+* ℂ) (hevc : ∀ x, ev (c x) = x) (hevt : ev T = (36 : ℂ)⁻¹)
    (hevr : ∀ i, ev (roots i) = traceRoot p H (hecke p i) (cmRadical/10)) :
    ∃ t a, SplitHeckeInput p t a := by
  have hz := heckeQ_primitive (p := p)
  obtain ⟨P, hrot⟩ := hecke_rotation_integral (by omega : 1 < p) hz r
  have h0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℂ)^p) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega : p ≠ 0)]
  exact split_from_hecke_functions h H hh hs N a hz r u v t ht A B hB hu hv hlog
    P hrot h0 c T roots F G hg hc hT hinf hfin htr hlow ev hevc hevt hevr

end Q494.Modular

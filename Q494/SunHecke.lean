import Q494.CurveJetCast
import Q494.LocalParamCast
import Q494.DigitTraceLog
import Q494.ModularHeckeFinal
import Q494.ModularHeckeTrace

namespace Q494.Modular
open Polynomial

variable {D S : Type*} [CommRing D] [CommRing S]
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3800000 in
theorem prime_from_hecke_functions {p : ℕ} [Fact p.Prime] (h : 7 < p)
    (H : ℂ → ℂ) (hh : H (cmRadical/10) ≠ 0) (hs : cmSignLaw p H)
    (N : ℕ → ℕ) (a : ℕ → ℕ → ℂ)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)
    (r u v t : PowerSeries ℤ) (ht : PowerSeries.constantCoeff t = 1)
    (A : ℕ → ℂ)
    (huZ : u = t * PowerSeries.subst (PowerSeries.X*t) (PowerSeries.mk franelFourth))
    (hvZ : v * PowerSeries.subst (PowerSeries.X^p) u = 1)
    (s : PowerSeries ℤ)
    (hsZ : s^2 = (1-16*PowerSeries.X)*(1+4*PowerSeries.X))
    (hcZ : PowerSeries.constantCoeff s = 1)
    (hparamZ : digitTheta (PowerSeries.X*t) =
      PowerSeries.X*t * PowerSeries.subst (PowerSeries.X*t) (PowerSeries.mk franelFourth) *
        PowerSeries.subst (PowerSeries.X*t) s)
    (hphi : ∀ x y : LaurentSeries ℂ,
      ((PowerSeries.X*PowerSeries.map (Int.castRingHom ℂ) t : PowerSeries ℂ) : LaurentSeries ℂ)*x = 1 →
      ((PowerSeries.subst (PowerSeries.X^3) (PowerSeries.X*PowerSeries.map (Int.castRingHom ℂ) t) :
        PowerSeries ℂ) : LaurentSeries ℂ)*y = 1 → Newton.phi x y = 0)
    (hw : let f := PowerSeries.mk (franelCoeff (p^2))
          let g := PowerSeries.mk (logCoeff (p^2))
          PowerSeries.X^p ∣ (f^2 + f * digitTheta g - g * digitTheta f) *
            PowerSeries.map (Int.castRingHom (ZMod (p^2))) s - f)
    (P : Polynomial (PowerSeries ℤ))
    (hrot : (∏ i ∈ Finset.range p, (1 - C (regularRotation p ζ r i) * X)) =
      P.map (traceAtPowerHom (by omega : 0 < p)))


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
    (∃ T a, SplitHeckeInput p T a) ∧ DoubleW p ∧ WeightedJet p := by
  let B := PowerSeries.map (Int.castRingHom (ZMod (p^2))) t
  let R := PowerSeries.map (Int.castRingHom (ZMod (p^2))) s
  have h0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℂ)^p) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega : p ≠ 0)]
  have htq := hecke_cusp_trace r u v t A hz h0 c T roots F G hg hc hT hinf hfin htr
  obtain ⟨hu,hv⟩ := CurveJet.cast_integral_pair p (by omega) t u v B rfl huZ hvZ
  obtain ⟨hR,hR0,hparam⟩ := CurveJet.cast_param p t s B R rfl rfl hsZ hcZ hparamZ
  have hb : PowerSeries.constantCoeff B = 1 := by
    unfold B
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, ht, map_one]
  have hlog : ∀ Q : PowerSeries (ZMod (p^2)), PowerSeries.constantCoeff Q = 0 →
      PowerSeries.subst Q (PowerSeries.X*B) = PowerSeries.X → PowerSeries.subst (PowerSeries.X*B) Q = PowerSeries.X →
      PowerSeries.X^p ∣ (PowerSeries.mk (franelCoeff (p^2)))^2 * digitTheta (PowerSeries.subst Q B) +
        PowerSeries.subst Q B * (PowerSeries.mk (franelCoeff (p^2)) * digitTheta (PowerSeries.mk (logCoeff (p^2))) -
        PowerSeries.mk (logCoeff (p^2)) * digitTheta (PowerSeries.mk (franelCoeff (p^2)))) := by
    intro Q hq hqt hqt'
    refine digit_log_of_wr p _ _ R _ ?_ hR0 (cusp_param_inverse B Q _ R hb hq hqt hqt' hparam) hw
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    simp [franelCoeff]
  constructor
  · exact split_from_hecke_functions h H hh hs N a hz r u v t ht A B rfl hu hv hlog
      P hrot h0 c T roots F G hg hc hT hinf hfin htr hlow ev hevc hevt hevr
  · exact CurveJet.from_parameter_and_trace p h A t u v (traceExtract p r) ht htq B rfl hu hv hlog
      R hR hR0 hparam (CurveValue.param_phi_reduce t ht B rfl (CurveValue.param_phi_integral t hphi))

end Q494.Modular

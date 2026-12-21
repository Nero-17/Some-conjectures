import Q494.LocalParamClosed
import Q494.LocalParamCast
import Q494.CurveJetLaurent
import Q494.CuspParam

namespace Q494.Eta.XCert
open PowerSeries Q494.CurveValue Q494.CurveJet Q494.Newton

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3500000

theorem phi_closed_cast {K : Type*} [CommRing K]
    {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord)
    (b : PowerSeries ℤ) (hb : constantCoeff b = 1) (hbi : b * integralX = 1)
    (B : PowerSeries K) (hB : PowerSeries.map (Int.castRingHom K) b = B)
    (U V : LaurentSeries K) (hu : ((X*B : PowerSeries K) : LaurentSeries K)*U = 1)
    (hv : ((PowerSeries.subst (X^3) (X*B) : PowerSeries K) : LaurentSeries K)*V = 1) :
    Newton.phi U V = 0 :=
  param_phi_reduce b hb B hB (param_phi_integral b (phi_closed h b hbi)) U V hu hv

theorem weightedJet_closed (p : ℕ) [Fact p.Prime] (hp : 7 < p) (a : CuspData p)
    {ord : (ℂ → ℂ) → ℕ → ℕ → ℚ} (h : RouseWebb ModularForm.eta ord)
    (b : PowerSeries ℤ) (hb : constantCoeff b = 1) (hbi : b * integralX = 1)
    (B : PowerSeries (ZMod (p^2))) (hB : PowerSeries.map (Int.castRingHom (ZMod (p^2))) b = B)
    (Q : PowerSeries (ZMod (p^2))) (hq : constantCoeff Q = 0) (htq : subst (X*B) Q = X)
    (hT : subst (Q^p) (X*B) = X^p*(1+(p : PowerSeries (ZMod (p^2)))*a.Z))
    (S : PowerSeries (ZMod (p^2))) (hs : S^2 = (1-16*X)*(1+4*X))
    (hparam : digitTheta (X*B) = X*B * subst (X*B) (PowerSeries.mk (franelCoeff (p^2))) *
      subst (X*B) S) : WeightedJet p := by
  have hb0 : constantCoeff B = 1 := by
    rw [← hB, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hb, map_one]
  have ht : constantCoeff (X*B) = 0 := by simp
  obtain ⟨U,V,hU,hx,hy⟩ := param_coordinates (X*B) B rfl hb0
  have hrel := phi_closed_cast h b hb hbi B hB U V hx hy
  exact local_from_laurent p hp a (X*B) Q ht hq htq hT U V hU hrel hx hy
    (param_laurent _ _ ht hx hy hrel (cusp_param_square _ _ S ht hs hparam))

end Q494.Eta.XCert

import Q494.CurveJetInject
import Q494.LocalLogDerivative
import Q494.CuspTransportTaylor

namespace Q494.CurveJet
open Q494.Newton Q494.CurveValue PowerSeries
noncomputable section

variable {S D : Type*} [CommRing S] [CommRing D]

theorem mapped_jac (G : S →+* D) {X Y J : S}
    (hj : J * jacDen X Y = 9 * jacDen Y X) :
    G J * jacDen (G X) (G Y) = 9 * jacDen (G Y) (G X) := by
  simpa only [jacDen, phiY, Newton.slope, cubicCoeff, quadraticCoeff, linearCoeff,
    map_mul, map_pow, map_sub, map_add, map_neg, map_ofNat] using congrArg G hj

theorem mapped_slope (G : S →+* D) (X Y : S) :
    G (phiY X Y) = phiY (G X) (G Y) := by
  simp only [phiY, Newton.slope, cubicCoeff, quadraticCoeff, linearCoeff,
    map_mul, map_pow, map_sub, map_add, map_neg, map_ofNat]

structure CuspData (p : ℕ) where
  P : PowerSeries (ZMod (p^2))
  V : PowerSeries (ZMod (p^2))
  M : PowerSeries (ZMod (p^2))
  E : PowerSeries (ZMod (p^2))
  Z : PowerSeries (ZMod (p^2))
  hv : constantCoeff V = 1
  hdeg : ∀ k, p ≤ k → coeff k P = 0
  hV : V ^ p * (1 + (p : PowerSeries (ZMod (p^2))) * Z) =
      subst (X ^ p * (1 + (p : PowerSeries (ZMod (p^2))) * Z)) V
  htrace : P * (V ^ p * ((1 + (p : PowerSeries (ZMod (p^2))) * Z) *
      subst (X ^ p * (1 + (p : PowerSeries (ZMod (p^2))) * Z))
        (PowerSeries.mk (franelCoeff (p^2))))) =
      PowerSeries.mk (franelCoeff (p^2)) * V ^ p + (p : PowerSeries (ZMod (p^2))) ^ 3 * E
  hexp : ∀ U : PowerSeries (ZMod (p^2)),
      PowerSeries.mk (franelCoeff (p^2)) * U = PowerSeries.mk (logCoeff (p^2)) →
      V ^ p = (∑ k ∈ Finset.range p,
        (-(p : PowerSeries (ZMod (p^2))) * U) ^ k *
        C ((k.factorial : ZMod (p ^ 2))⁻¹)) + X ^ p * M

set_option maxHeartbeats 1400000 in
theorem from_cusp (p : ℕ) [Fact p.Prime] (hp : 7 < p) (a : CuspData p)
    (ι : ZMod (p^2) →+* S) (G : S →+* D) (hi : Function.Injective G)
    (q : PowerSeries (ZMod (p^2)) →+* D)
    (t : PowerSeries (ZMod (p^2))) (ht : constantCoeff t = 0)
    (x y U V J B R : S) (hx : G x = q t) (hy : G y = q (subst (X^3) t))
    (star : S →+* S) (theta : S →+ S)
    (rule : ∀ u v, theta (u*v) = theta u * v + u * theta v)
    (hphi : phi U V = 0) (hd : theta U = -U) (hslope : IsUnit (phiY U V))
    (hj : J * jacDen U V = 9 * jacDen V U) (hc : theta J = 2 * J * B)
    (hr : R*R*J = star J) (hs : (p : S) ∣ R - J^((p-1)/2))
    (h2 : IsUnit (2 : D))
    (hJ : q (cuspSubst t ht (PowerSeries.mk (franelCoeff (p^2)))) ^ 2 =
      G J * q (cuspSubstThree t ht (PowerSeries.mk (franelCoeff (p^2)))) ^ 2)
    (W Jt : D) (hw : (p : D) ∣ W - G (star V))
    (hlift : phi (G (star U) + (p : D) * q (cuspSubst t ht a.Z) * (-G (star U))) W = 0)
    (hu : IsUnit (jacDen (G (star U) + (p : D) * q (cuspSubst t ht a.Z) * (-G (star U))) W))
    (hjt : Jt * jacDen (G (star U) + (p : D) * q (cuspSubst t ht a.Z) * (-G (star U))) W =
      9 * jacDen W (G (star U) + (p : D) * q (cuspSubst t ht a.Z) * (-G (star U))))
    (hJs : ∀ FT : PowerSeries (ZMod (p^2)),
      FT = subst (X ^ p * (1 + (p : PowerSeries (ZMod (p^2))) * a.Z))
        (PowerSeries.mk (franelCoeff (p^2))) →
      q (cuspSubst t ht FT) ^ 2 = Jt * q (cuspSubstThree t ht FT) ^ 2) :
    trunc ι franelCoeff y = R * (trunc ι franelCoeff x + (p : S) * star B * trunc ι logCoeff x) := by
  let H := G.comp star
  have hv := hslope.map H
  rw [mapped_slope] at hv
  obtain ⟨v,hv⟩ := hv.exists_right_inv
  apply descend ι G hi q t ht x y R (star B) hx hy
  exact cusp_transport_taylor p (by omega) a.P a.V a.M a.E a.Z a.hv a.hdeg a.hV a.htrace
    a.hexp t ht q (G J) (H J) (G R) (H B) h2 hJ (H U) (H V) W v Jt hv
    (by rw [← map_phi, hphi, map_zero]) hw hlift hu (mapped_jac H hj) hjt
    (jacobian_cusp_log H theta rule hphi hd hj hc hv) hJs
    (by simpa only [pow_two, map_mul] using congrArg G hr)
    (by simpa only [map_natCast, map_sub, map_pow] using map_dvd G hs)

end
end Q494.CurveJet

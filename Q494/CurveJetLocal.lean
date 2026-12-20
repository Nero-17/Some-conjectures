import Q494.CurveJetShift
import Q494.LocalWeighted
import Q494.PhiLocalTheta

namespace Q494.CurveJet
open Q494.Newton Q494.CurveValue Q494.PhiEisenstein PowerSeries

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3200000

variable {D : Type*} [CommRing D]

theorem inverse_image {S : Type*} [CommRing S] (G : S →+* D) {x u : S} {z : D}
    (h : x * u = 1) (hz : z * G u = 1) : G x = z := by
  calc
    G x = G x * (z * G u) := by rw [hz, mul_one]
    _ = z * G (x*u) := by rw [map_mul]; ring
    _ = z := by rw [h, map_one, mul_one]

theorem jac_cancel {u v f g j : D} (hu : IsUnit (jacDen u v))
    (hj : j * jacDen u v = 9 * jacDen v u)
    (h : jacDen u v * f^2 = 9 * jacDen v u * g^2) : f^2 = j * g^2 := by
  apply hu.mul_left_cancel
  rw [h, ← hj]
  ring

theorem local_from_series (p : ℕ) [Fact p.Prime] (hp : 7 < p) (a : CuspData p)
    (G : LocalCurve p →+* D) (hi : Function.Injective G)
    (q : PowerSeries (ZMod (p^2)) →+* D) (σ : D →+* D)
    (hsig : ∀ f, σ (q f) = q (subst (X^p) f))
    (hmod : ∀ f, (p : D) ∣ σ f - f^p)
    (t Q : PowerSeries (ZMod (p^2))) (ht : constantCoeff t = 0)
    (hq : constantCoeff Q = 0) (htq : subst t Q = X)
    (hT : subst (Q^p) t = X^p*(1+(p : PowerSeries (ZMod (p^2)))*a.Z))
    (hu : q t * G (localX p) = 1) (hv : q (subst (X^3) t) * G (localY p) = 1)
    (hJ : jacDen (G (localX p)) (G (localY p)) *
        q (cuspSubst t ht (PowerSeries.mk (franelCoeff (p^2)))) ^ 2 =
      9 * jacDen (G (localY p)) (G (localX p)) *
        q (cuspSubstThree t ht (PowerSeries.mk (franelCoeff (p^2)))) ^ 2) :
    WeightedJet p := by
  have hu36 : IsUnit (36 : ZMod (p^2)) :=
    IsUnit.of_mul_eq_one _ (reflect_units p Fact.out hp).2.1
  have hux : IsUnit (localX p) := local_unit_of_diagonal p (curveX p)
    (by rw [diagonal_X]; exact hu36)
  have huy : IsUnit (localY p) := local_unit_of_diagonal p (curveY p)
    (by rw [diagonal_Y]; exact hu36)
  obtain ⟨x,hx⟩ := hux.exists_right_inv
  obtain ⟨y,hy⟩ := huy.exists_right_inv
  rw [mul_comm] at hx hy
  have hslope := local_phiY_unit_of_prime hp
  obtain ⟨theta,rule,hd,_⟩ := local_theta hslope
  obtain ⟨J,B,R,hj,hc,_,hroot,hr,hs⟩ := local_JCR p hp theta rule hd
  have hden : IsUnit (jacDen (localX p) (localY p)) := by
    rw [localX, localY, ← jacDen_map]
    apply local_unit_of_diagonal
    rw [jacDen_map, diagonal_X, diagonal_Y]
    exact (jac_units p hp).2.2.2
  let i : ZMod (p^2) →+* LocalCurve p :=
    (algebraMap (Curve p) (LocalCurve p)).comp
      ((Ideal.Quotient.mk (Ideal.span {integralPhi p})).comp (Polynomial.C.comp Polynomial.C))
  have h2 : IsUnit (2 : D) := by
    simpa only [map_ofNat] using (jac_units p hp).1.map (G.comp i)
  apply local_weighted p hp i x y J B R hx hy theta rule hd hj hc hroot
  exact shift_transport p hp a i G hi q σ hsig hmod t Q ht hq htq hT
    x y _ _ J B R (inverse_image G hx hu) (inverse_image G hy hv) hx
    (localStar p hp) theta (localStar_X p hp) (localStar_Y p hp) rule
    (local_relation p) hd hslope hj hc hr hs h2 hden
    (jac_cancel (by rw [← jacDen_map]; exact hden.map G) (mapped_jac G hj) hJ)

end Q494.CurveJet

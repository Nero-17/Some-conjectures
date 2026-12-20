import Q494.CurveJetProof
import Q494.CuspShift
import Q494.LocalJacobian

namespace Q494.CurveJet
open Q494.Newton Q494.CurveValue PowerSeries
variable {S D : Type*} [CommRing S] [CommRing D]

theorem shift_inverse {x u P z : D} {p : ℕ} (h : x*u = 1) (hp : P^2 = 0)
    (σ : D →+* D) (hs : σ x = x^p * (1+P*z)) :
    σ u = u^p + P*z*(-u^p) := by
  have hu : IsUnit (σ x) := (IsUnit.of_mul_eq_one u h).map σ
  apply hu.mul_left_cancel
  rw [← map_mul, h, map_one, hs]
  have he : x^p * u^p = 1 := by rw [← mul_pow, h, one_pow]
  linear_combination -he + x^p*u^p*z^2*hp

set_option maxHeartbeats 2000000 in
theorem shift_transport (p : ℕ) [Fact p.Prime] (hp : 7 < p) (a : CuspData p)
    (ι : ZMod (p^2) →+* S) (G : S →+* D) (hi : Function.Injective G)
    (q : PowerSeries (ZMod (p^2)) →+* D) (σ : D →+* D)
    (hsig : ∀ f, σ (q f) = q (subst (X^p) f))
    (hmod : ∀ f, (p : D) ∣ σ f - f^p)
    (t Q : PowerSeries (ZMod (p^2))) (ht : constantCoeff t = 0)
    (hq : constantCoeff Q = 0) (htq : subst t Q = X)
    (hT : subst (Q^p) t = X^p*(1+(p : PowerSeries (ZMod (p^2)))*a.Z))
    (x y U V J B R : S) (hx : G x = q t) (hy : G y = q (subst (X^3) t))
    (hxu : x*U = 1)
    (star : S →+* S) (theta : S →+ S)
    (hU : star U = U^p) (hV : (p : S) ∣ star V - V^p)
    (rule : ∀ u v, theta (u*v) = theta u * v + u * theta v)
    (hphi : phi U V = 0) (hd : theta U = -U) (hslope : IsUnit (phiY U V))
    (hj : J * jacDen U V = 9 * jacDen V U) (hc : theta J = 2 * J * B)
    (hr : R*R*J = star J) (hs : (p : S) ∣ R - J^((p-1)/2))
    (h2 : IsUnit (2 : D)) (hu : IsUnit (jacDen U V))
    (hJ : q (cuspSubst t ht (PowerSeries.mk (franelCoeff (p^2)))) ^ 2 =
      G J * q (cuspSubstThree t ht (PowerSeries.mk (franelCoeff (p^2)))) ^ 2) :
    trunc ι franelCoeff y = R * (trunc ι franelCoeff x + (p : S) * star B * trunc ι logCoeff x) := by
  have hp2 : (p : D)^2 = 0 := by
    simpa only [map_pow, map_natCast, map_zero] using congrArg q (digit_series_sq p)
  have htx : σ (q t) = (q t)^p * (1 + (p : D) * q (cuspSubst t ht a.Z)) := by
    have hz := cusp_shift p a Q t hq ht htq hT X
    rw [cuspSubst_X, ← cuspSubst_apply _ (show constantCoeff
      ((X : PowerSeries (ZMod (p^2)))^p * (1 + (p : PowerSeries (ZMod (p^2))) * a.Z)) = 0 by
      rw [map_mul, map_pow, constantCoeff_X, zero_pow (by omega : p ≠ 0), zero_mul]),
      cuspSubst_X, map_mul, map_pow, cuspSubst_X, map_add, map_one, map_mul, map_natCast] at hz
    rw [hsig, hz, map_mul, map_pow, map_add, map_one, map_mul, map_natCast]
  have hux : q t * G U = 1 := by rw [← hx, ← map_mul, hxu, map_one]
  have hz := shift_inverse hux hp2 σ htx
  rw [← map_pow, ← hU] at hz
  refine from_cusp p hp a ι G hi q t ht x y U V J B R hx hy star theta rule hphi hd
    hslope hj hc hr hs h2 hJ (σ (G V)) (σ (G J)) ?_ ?_ ?_ ?_ ?_
  · have hv : (p : D) ∣ G (star V) - G V^p := by
      simpa only [map_natCast, map_sub, map_pow] using map_dvd G hV
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (hmod (G V)) hv
  · rw [← hz, ← map_phi, ← map_phi, hphi, map_zero, map_zero]
  · rw [← hz, ← jacDen_map, ← jacDen_map]
    exact (hu.map G).map σ
  · rw [← hz]
    exact mapped_jac (σ.comp G) hj
  · intro FT hFT
    subst FT
    have e := congrArg σ hJ
    simp only [map_mul, map_pow, hsig, cusp_shift p a Q t hq ht htq hT,
      cusp_shift_three p a Q t hq ht htq hT] at e
    exact e

end Q494.CurveJet

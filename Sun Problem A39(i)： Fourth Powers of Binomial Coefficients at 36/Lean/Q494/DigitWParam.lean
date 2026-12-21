import Q494.DigitWChain
import Q494.DigitWProduct
import Q494.DigitWDeriv
import Q494.CuspDen

namespace Q494
open PowerSeries

private theorem digit_param_cancel {R : Type*} [CommRing R]
    (p T V VT dV dVT dT F G : R) (hu : IsUnit V) (hu' : IsUnit VT)
    (h : V * dT * (VT - dVT) = p * T * VT * (V - dV))
    (hf : (V - dV)*F = V) (hg : (VT - dVT)*G = VT) :
    dT * F = p * T * G := by
  apply (hu.mul hu').mul_left_cancel
  linear_combination F*G*h - V*dT*F*hg + p*T*VT*G*hf

set_option maxHeartbeats 1200000 in
theorem digit_param {R : Type*} [CommRing R] (p : ℕ) (hp : 0 < p)
    (V B F S : PowerSeries R) (hv : constantCoeff V = 1)
    (hV : V^p * B = subst (X^p * B) V)
    (hf : (V - digitTheta V) * F * S = V) :
    digitTheta (X^p * B) * F * S =
      (p : PowerSeries R) * (X^p * B) * subst (X^p * B) F * subst (X^p * B) S := by
  have ht : HasSubst ((X : PowerSeries R)^p * B) := by
    apply HasSubst.of_constantCoeff_zero
    change constantCoeff (X^p * B) = 0
    rw [map_mul, map_pow, constantCoeff_X, zero_pow hp.ne', zero_mul]
  have hu : IsUnit V := isUnit_iff_constantCoeff.mpr (by rw [hv]; exact isUnit_one)
  have hu' : IsUnit (subst (X^p * B) V) :=
    by simpa only [PowerSeries.coe_substAlgHom] using hu.map (PowerSeries.substAlgHom (R := R) ht)
  have hg := congrArg (PowerSeries.substAlgHom (R := R) ht) hf
  simp only [map_mul, map_sub, PowerSeries.coe_substAlgHom] at hg
  rw [mul_assoc] at hf hg
  rw [mul_assoc, mul_assoc ((p : PowerSeries R) * _)]
  refine digit_param_cancel _ _ _ _ _ _ _ _ _ hu hu' ?_ hf hg
  have hchain := digit_theta_subst (X^p * B) V ht
  rw [← hV, digitTheta_mul (V^p) B] at hchain
  have hx : digitTheta ((X : PowerSeries R)^p) =
      (p : PowerSeries R) * X^p := by
    simpa [digitTheta] using digit_theta_T p (0 : PowerSeries R)
  rw [← hV]
  rw [digitTheta_mul (X^p) B, hx] at hchain ⊢
  linear_combination V*hchain - X^p*B^2*digit_theta_power V p

end Q494


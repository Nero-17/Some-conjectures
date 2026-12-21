import Q494.CuspChange
import Q494.DigitWChain

namespace Q494
open PowerSeries

variable {R : Type*} [CommRing R]

theorem cusp_param_square (t F S : PowerSeries R) (ht : constantCoeff t = 0)
    (hs : S^2 = (1-16*X)*(1+4*X))
    (hparam : digitTheta t = t * subst t F * subst t S) :
    digitTheta t ^ 2 = t^2 * (cuspSubst t ht F)^2 * ((1-16*t)*(1+4*t)) := by
  have h := congrArg (cuspSubst t ht) hs
  simp only [map_pow, map_mul, map_sub, map_add, map_one, map_ofNat, cuspSubst_X] at h
  rw [hparam, ← cuspSubst_apply _ ht F, ← cuspSubst_apply _ ht S, mul_pow, mul_pow, h]

private theorem cusp_cancel_X {a b : PowerSeries R} (h : X*a = X*b) : a = b := by
  ext n
  have he := congrArg (coeff (n+1)) h
  rw [coeff_succ_X_mul, coeff_succ_X_mul] at he
  exact he

theorem cusp_param_inverse (B Q F S : PowerSeries R)
    (hB : constantCoeff B = 1) (hq : constantCoeff Q = 0)
    (hqt : subst Q (X*B) = X) (htq : subst (X*B) Q = X)
    (hparam : digitTheta (X*B) = X*B * subst (X*B) F * subst (X*B) S) :
    (subst Q B - digitTheta (subst Q B))*F*S = subst Q B := by
  have ht : constantCoeff (X*B) = 0 := by simp
  have hu : IsUnit B := isUnit_iff_constantCoeff.mpr (by rw [hB]; exact isUnit_one)
  have hcomp (a b : PowerSeries R) (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
      (hab : subst b a = X) (f : PowerSeries R) :
      cuspSubst b hb (cuspSubst a ha f) = f := by
    rw [cusp_comp, cuspSubst_apply, hab, ← map_algebraMap_eq_subst_X]
    ext n
    simp
  have hinj : Function.Injective (cuspSubst (X*B) ht) :=
    Function.LeftInverse.injective (hcomp (X*B) Q ht hq hqt)
  have hb : cuspSubst (X*B) ht (subst Q B) = B := by
    rw [← cuspSubst_apply _ hq]
    exact hcomp Q _ hq ht htq B
  have hθ := digit_theta_subst (X*B) (subst Q B) (HasSubst.of_constantCoeff_zero ht)
  rw [← cuspSubst_apply _ ht, hb, hparam] at hθ
  have hd : digitTheta B = subst (X*B) F * subst (X*B) S *
      subst (X*B) (digitTheta (subst Q B)) := by
    apply hu.mul_left_cancel
    apply cusp_cancel_X
    linear_combination hθ
  have hX : digitTheta (X : PowerSeries R) = X := by simp [digitTheta, derivative_X]
  rw [digitTheta_mul, hX] at hparam
  have hcoef : B + digitTheta B = B * subst (X*B) F * subst (X*B) S := by
    apply cusp_cancel_X
    linear_combination hparam
  apply hinj
  rw [map_mul, map_mul, map_sub, hb, cuspSubst_apply, cuspSubst_apply, cuspSubst_apply]
  linear_combination hd - hcoef

end Q494


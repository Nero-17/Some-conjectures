import Q494.T2CurveValue

namespace Q494.CuspTaylor
open Q494.Newton Q494.CurveValue
variable {K : Type*} [CommRing K]

def dSlope (X Y A B : K) :=
  12*Y^2*B + 3*((-3*X^2+24*X+18)*A*Y^2 + cubicCoeff X*2*Y*B)
  + 2*((36*X^2+774*X+288)*A*Y + quadraticCoeff X*B)
  + (54*X^2+576*X-9568)*A

def dDen (X Y A B : K) :=
  (2*X-12)*A*(phiY Y X)^2 +
  (X-16)*(X+4)*2*phiY Y X*dSlope Y X B A

private theorem prod {e a b c d : K} (he : e^2 = 0) :
    (a+e*b)*(c+e*d) = a*c+e*(b*c+a*d) := by
  linear_combination b*d*he

private theorem sq {e a b : K} (he : e^2 = 0) :
    (a+e*b)^2 = a^2+e*(2*a*b) := by
  linear_combination b^2*he

set_option maxHeartbeats 800000 in
theorem slope_shift {e : K} (he : e^2 = 0) (X Y A B : K) :
    phiY (X+e*A) (Y+e*B) = phiY X Y + e*dSlope X Y A B := by
  have hc : cubicCoeff (X+e*A) = cubicCoeff X + e*((-3*X^2+24*X+18)*A) := by
    unfold cubicCoeff
    linear_combination ((12-3*X)*A^2-e*A^3)*he
  have hq : quadraticCoeff (X+e*A) = quadraticCoeff X + e*((36*X^2+774*X+288)*A) := by
    unfold quadraticCoeff
    linear_combination ((387+36*X)*A^2+12*e*A^3)*he
  have hl : linearCoeff (X+e*A) = linearCoeff X + e*((54*X^2+576*X-9568)*A) := by
    unfold linearCoeff
    linear_combination ((288+54*X)*A^2+18*e*A^3)*he
  have hy : (Y+e*B)^3 = Y^3+e*(3*Y^2*B) := by
    linear_combination (3*Y*B^2+e*B^3)*he
  unfold phiY Newton.slope dSlope
  rw [hc,hq,hl,hy,sq he]
  simp only [mul_assoc, prod he]
  ring

theorem den_shift {e : K} (he : e^2 = 0) (X Y A B : K) :
    jacDen (X+e*A) (Y+e*B) = jacDen X Y + e*dDen X Y A B := by
  have h : (X+e*A-16)*(X+e*A+4) = (X-16)*(X+4)+e*((2*X-12)*A) := by
    linear_combination A^2*he
  unfold jacDen dDen
  rw [h,slope_shift he,sq he,prod he]
  ring

private theorem symm_phi (X Y : K) : phi X Y = phi Y X := by
  unfold phi
  ring

theorem lift_shift {p X Y Z v W : K} (hp : p^2 = 0)
    (hv : phiY X Y*v = 1) (h : phi X Y = 0)
    (hw : p ∣ W-Y) (ht : phi (X+p*Z*(-X)) W = 0) :
    W = Y+p*Z*(X*phiY Y X*v) := by
  obtain ⟨w, hw⟩ := hw
  rw [show W = Y+p*w by linear_combination hw] at ht ⊢
  rw [show X+p*Z*(-X) = X+p*(Z*(-X)) by ring,
      phi_taylor (X+p*(Z*(-X))) Y (p*w) (by rw [mul_pow,hp,zero_mul]),
      symm_phi (X+p*(Z*(-X))) Y,
      phi_taylor Y X (p*(Z*(-X))) (by rw [mul_pow,hp,zero_mul]),
      symm_phi Y X, h,
      show phiY (X+p*(Z*(-X))) Y =
        phiY X Y + p*dSlope X Y (Z*(-X)) 0 by
          simpa using slope_shift hp X Y (Z*(-X)) 0] at ht
  linear_combination v*ht - p*w*hv - v*dSlope X Y (Z*(-X)) 0*w*hp

theorem j_taylor {p X Y Z v W J J' C : K} (hp : p^2 = 0)
    (hv : phiY X Y*v = 1) (h : phi X Y = 0)
    (hw : p ∣ W-Y) (ht : phi (X+p*Z*(-X)) W = 0)
    (hu : IsUnit (jacDen (X+p*Z*(-X)) W))
    (hj : J*jacDen X Y = 9*jacDen Y X)
    (hj' : J'*jacDen (X+p*Z*(-X)) W = 9*jacDen W (X+p*Z*(-X)))
    (hc : 2*J*C*jacDen X Y + J*dDen X Y (-X) (X*phiY Y X*v) =
        9*dDen Y X (X*phiY Y X*v) (-X)) :
    J' = J*(1+2*p*Z*C) := by
  have he : (p*Z)^2 = 0 := by rw [mul_pow,hp,zero_mul]
  apply hu.mul_right_cancel
  rw [hj', lift_shift hp hv h hw ht, den_shift he, den_shift he]
  linear_combination -hj - p*Z*hc - 2*J*C*dDen X Y (-X) (X*phiY Y X*v)*he

end Q494.CuspTaylor


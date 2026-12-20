import Q494.LocalJacobian
import Q494.CuspSubst
import Q494.DigitWChain

noncomputable section
namespace Q494.CurveValue
open Q494.Newton PowerSeries
variable {S K : Type*} [CommRing S] [CommRing K]

theorem param_inverse_square {x X F dx dX n : K} (hx : x*X = 1)
    (hd : dx*X + x*dX = 0)
    (ht : dx^2 = n*x^2*F^2*((1-16*x)*(1+4*x))) :
    dX^2 = n*(X-16)*(X+4)*F^2 := by
  have he : dX = -(dx*X^2) := by linear_combination X*hd - dX*hx
  have ha : X^2 * ((1-16*x)*(1+4*x)) = (X-16)*(X+4) := by
    have hb : X*(1-16*x) = X-16 := by linear_combination -16*hx
    have hc : X*(1+4*x) = X+4 := by linear_combination 4*hx
    rw [← hb, ← hc]
    ring
  rw [he, neg_sq, mul_pow, ht]
  calc
    _ = n * (x*X)^2 * (X^2 * ((1-16*x)*(1+4*x))) * F^2 := by ring
    _ = _ := by rw [hx, ha]; ring

theorem param_jacobian {X Y Fx Fy dX dY : K}
    (hp : phiY Y X * dX + phiY X Y * dY = 0)
    (hx : dX^2 = 1*(X-16)*(X+4)*Fx^2) (hy : dY^2 = 9*(Y-16)*(Y+4)*Fy^2) :
    jacDen X Y * Fx^2 = 9 * jacDen Y X * Fy^2 := by
  unfold jacDen
  linear_combination (phiY Y X * dX - phiY X Y * dY) * hp -
    (phiY Y X)^2 * hx + (phiY X Y)^2 * hy

theorem param_curve {ev : S →+* K} (d : S →+ K)
    (rule : ∀ a b, d (a*b) = d a * ev b + ev a * d b)
    {x y X Y : S} {Fx Fy : K}
    (hphi : phi X Y = 0) (hx : x*X = 1) (hy : y*Y = 1)
    (hfx : (d x)^2 = 1*(ev x)^2*Fx^2*((1-16*ev x)*(1+4*ev x)))
    (hfy : (d y)^2 = 9*(ev y)^2*Fy^2*((1-16*ev y)*(1+4*ev y))) :
    jacDen (ev X) (ev Y) * Fx^2 = 9 * jacDen (ev Y) (ev X) * Fy^2 := by
  have h1 : d 1 = 0 := by simpa using (rule 1 1).symm
  have ht := derivative_phi ev d rule X Y
  rw [hphi, map_zero] at ht
  exact param_jacobian ht.symm
    (param_inverse_square (by rw [← map_mul, hx, map_one]) (by rw [← rule, hx, h1]) hfx)
    (param_inverse_square (by rw [← map_mul, hy, map_one]) (by rw [← rule, hy, h1]) hfy)

theorem param_theta_three (t : PowerSeries K) :
    digitTheta (PowerSeries.subst ((X : PowerSeries K)^3) t) =
      (3 : PowerSeries K) * PowerSeries.subst ((X : PowerSeries K)^3) (digitTheta t) := by
  have ht : PowerSeries.HasSubst ((X : PowerSeries K)^3) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      change PowerSeries.constantCoeff ((X : PowerSeries K)^3) = 0
      simp)
  have h3 : digitTheta ((X : PowerSeries K)^3) = 3 * X^3 := by
    have hx : digitTheta (X : PowerSeries K) = X := by simp [digitTheta, derivative_X]
    rw [pow_succ, pow_two, digitTheta_mul, digitTheta_mul, hx]
    ring
  have h := digit_theta_subst (X^3) t ht
  rw [h3, mul_assoc, mul_left_comm (3 : PowerSeries K)] at h
  ext n
  have e := congrArg (coeff (n+3)) h
  simp only [coeff_X_pow_mul', if_pos (show 3 ≤ n+3 by omega), Nat.add_sub_cancel] at e
  exact e

end Q494.CurveValue

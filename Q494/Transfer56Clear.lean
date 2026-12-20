import Q494.SchwarzActual

namespace Q494

set_option maxHeartbeats 1800000 in
theorem transfer56_clear (X : ℂ → ℂ) (z q c H i j k p : ℂ)
    (hx : X z ≠ 0) (hr : (X z-16)*(X z+4) ≠ 0)
    (hd : deriv X z ≠ 0) (hc : c ≠ 0)
    (hH : q*X z = H) (hi : q*deriv X z = c*i)
    (hj : q*deriv (deriv X) z = c^2*j)
    (hk : q*deriv (deriv (deriv X)) z = c^3*k)
    (hp : schwarzActual X z = (X z)^4*p) :
    2*H^2*p*i^4 = (H-16*q)^2*(H+4*q)^2*(3*j^2-2*k*i) := by
  rw [schwarzActual, if_neg hx, if_neg hr, div_eq_iff (pow_ne_zero 4 hd)] at hp
  have h : 2*(X z)^2*p*(deriv X z)^4 =
      (X z-16)^2*(X z+4)^2*
        (3*(deriv (deriv X) z)^2-2*deriv (deriv (deriv X)) z*deriv X z) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    linear_combination -2 * hp
  apply mul_left_cancel₀ (pow_ne_zero 4 hc)
  rw [← hH]
  calc
    _ = 2*(q*X z)^2*p*(c*i)^4 := by ring
    _ = q^6*(2*(X z)^2*p*(deriv X z)^4) := by rw [← hi]; ring
    _ = (q*X z-16*q)^2*(q*X z+4*q)^2*
        (3*(q*deriv (deriv X) z)^2-2*(q*deriv (deriv (deriv X)) z)*(q*deriv X z)) := by
      rw [h]
      ring
    _ = _ := by rw [hj, hk, hi]; ring

end Q494

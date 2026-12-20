import Q494.SchwarzJet

namespace Q494
variable {L : Type*} [Field L] [CharZero L]

set_option maxHeartbeats 2000000 in
theorem trace50_jet (θ : L →+ L) (mul : ∀ x y, θ (x*y) = θ x*y+x*θ y)
    (U A I J K P D : L) (hu : U ≠ 0) (ha : A ≠ 0)
    (du : θ U = (A-1)*U) (hi : A*I = -U)
    (di : θ I = A*(J+I)) (dj : θ J = A*(K+J))
    (h : P*I^4 = U^2*D^2*(3/2*J^2-K*I)) :
    P*A^2 = D^2*((θ (θ A-A)-2*(θ A-A))*A-3/2*(θ A-A)^2) := by
  have hn : I ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hi
    exact hu (neg_eq_zero.mp hi.symm)
  have hj : A^2*J+I*(θ A+A) = 0 := by
    have r := congrArg θ hi
    rw [mul, map_neg, du, di] at r
    linear_combination r - (A-1)*hi
  have hk : A^3*K+(3*A*θ A+A^2)*J+I*(θ (θ A)+θ A) = 0 := by
    have r := congrArg θ hj
    rw [map_zero, map_add, mul, mul, map_add, pow_two, mul, di, dj] at r
    linear_combination r - A*hj
  have hu' : U = -(A*I) := by rw [hi, neg_neg]
  rw [hu'] at h
  rw [map_sub]
  apply mul_left_cancel₀ (pow_ne_zero 4 hn)
  linear_combination A^2*h + D^2*I^2*(3/2*(A^2*J-I*(θ A+A))+I*(3*θ A+A))*hj -
    D^2*I^3*A*hk

end Q494

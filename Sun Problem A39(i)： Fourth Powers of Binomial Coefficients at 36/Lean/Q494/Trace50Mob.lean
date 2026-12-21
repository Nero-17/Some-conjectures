import Q494.Trace50Jet

namespace Q494
variable {L : Type*} [Field L] [CharZero L]

set_option maxHeartbeats 1500000 in
theorem trace50_mob (d : L →+ L) (mul : ∀ x y, d (x*y) = d x*y+x*d y)
    (t z U I J K P : L) (ht : d t = 1) (ht0 : t ≠ 0) (hu : U ≠ 0)
    (du : schwarzTheta d t U = (t*d z-1)*U)
    (hi : t*d z*I = -U)
    (di : schwarzTheta d t I = t*d z*(J+I))
    (dj : schwarzTheta d t J = t*d z*(K+J))
    (h : P*I^4 = U^2*(franelD t)^2*(3/2*J^2-K*I)) :
    (d (d (d z))/d z-3/2*(d (d z)/d z)^2) * (t*franelD t)^2 = P := by
  have hz : d z ≠ 0 := by
    intro e
    simp [e, hu] at hi
  have hm : ∀ x y, schwarzTheta d t (x*y) =
      schwarzTheta d t x*y+x*schwarzTheta d t y := by
    intro x y
    rw [schwarzTheta_apply, schwarzTheta_apply, schwarzTheta_apply, mul]
    ring
  have ha := mul_ne_zero ht0 hz
  have hj := trace50_jet (schwarzTheta d t) hm U (t*d z) I J K P (franelD t)
    hu ha du hi di dj h
  have he := schwarz_jet d mul t z ht ht0 hz
  dsimp only at he
  apply mul_right_cancel₀ (pow_ne_zero 2 ha)
  rw [hj]
  linear_combination (franelD t)^2*he

end Q494

import Q494.T2Transport

namespace Q494
open Finset

private theorem digit_four {R : Type*} [CommRing R] (p x : R) (hp : p^2 = 0) :
    (1 + p*x)^4 = 1 + 4*p*x := by
  linear_combination (6*x^2 + 4*p*x^3 + p^2*x^4) * hp

set_option maxHeartbeats 800000 in
theorem digit_sym (p m n j : ℕ) (hj : j ≤ m) :
    (∑ r ∈ range (n+1), ((m.choose j : ZMod (p^2)) * (n.choose r : ZMod (p^2)) *
      (1+(p : ZMod (p^2))*((m : ZMod (p^2))*harmonicCoeff (p^2) n - (j : ZMod (p^2))*harmonicCoeff (p^2) r -
        ((m-j : ℕ) : ZMod (p^2))*harmonicCoeff (p^2) (n-r))))^4) =
    (m.choose j : ZMod (p^2))^4 * (franelCoeff (p^2) n + (p : ZMod (p^2))*(m : ZMod (p^2))*logCoeff (p^2) n) := by
  have hp : (p : ZMod (p^2))^2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  let f (r : ℕ) := (m.choose j : ZMod (p^2))^4 * (n.choose r : ZMod (p^2))^4 *
    (4*(p : ZMod (p^2))*(j : ZMod (p^2))*harmonicCoeff (p^2) r)
  have hz : (∑ r ∈ range (n+1), (f (n+1-1-r) - f r)) = 0 := by
    rw [sum_sub_distrib, sum_range_reflect, sub_self]
  conv_rhs => rw [← add_zero ((m.choose j : ZMod (p^2))^4 * _), ← hz]
  unfold franelCoeff logCoeff
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  have h : r ≤ n := Nat.le_of_lt_succ (mem_range.mp hr)
  dsimp only [f]
  rw [Nat.add_sub_cancel, Nat.choose_symm h, Nat.cast_sub hj, mul_pow, digit_four _ _ hp]
  ring

end Q494


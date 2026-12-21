import Q494.ReflectPair
import Q494.T2Transport

namespace Q494
open Finset

theorem reflection_harmonic_step (p : ℕ)
    (hu : ∀ i < p, 0 < i → IsUnit (i : ZMod (p^2))) :
    ∀ i < p, 0 < i → (i : ZMod (p^2)) *
      (harmonicCoeff (p^2) i - harmonicCoeff (p^2) (i-1)) = 1 := by
  rintro (_|i) hi hpos
  · omega
  simp only [harmonicCoeff, Nat.succ_sub_one, sum_range_succ, add_sub_cancel_left]
  exact ZMod.mul_inv_of_unit _ (hu _ hi hpos)

theorem reflection_odd_sum (m n : ℕ) :
    (∑ l ∈ range (n+1), 4*((n : ZMod m)-2*(l : ZMod m))*(n.choose l : ZMod m)^4) = 0 := by
  let f (l : ℕ) := 4*(l : ZMod m)*(n.choose l : ZMod m)^4
  calc
    _ = ∑ l ∈ range (n+1), (f (n+1-1-l) - f l) := by
      refine sum_congr rfl fun l hl => ?_
      have h : l ≤ n := Nat.le_of_lt_succ (mem_range.mp hl)
      dsimp only [f]
      rw [Nat.add_sub_cancel, Nat.choose_symm h, Nat.cast_sub h]
      ring
    _ = 0 := by rw [sum_sub_distrib, sum_range_reflect, sub_self]

set_option maxHeartbeats 800000 in
theorem reflect_row (p n : ℕ) (hn : n < p)
    (hu : ∀ i < p, 0 < i → IsUnit (i : ZMod (p^2)))
    (hp : (p : ZMod (p^2))^2 = 0)
    (hd : ∑ l ∈ range (n+1), (n.choose l : ZMod (p^2))^4 *
      (1 + 4*((n : ZMod (p^2))-2*(l : ZMod (p^2)))*(harmonicCoeff (p^2) n-harmonicCoeff (p^2) (n-l))) =
        (-1 : ZMod (p^2))^n * ((2*n).choose n : ZMod (p^2))) :
    (∑ l ∈ range (n+1), (8*(p : ZMod (p^2))-(4*(n : ZMod (p^2))+1)-4*((n : ZMod (p^2))-2*(l : ZMod (p^2))))*
      ((p-1-n+l).choose (p-1-n) : ZMod (p^2))^4) =
    -(4*(n : ZMod (p^2))+1)*(franelCoeff (p^2) n-(p : ZMod (p^2)) * logCoeff (p^2) n)+
      4*(p : ZMod (p^2)) * franelCoeff (p^2) n+4*(p : ZMod (p^2)) * ((-1 : ZMod (p^2))^n * ((2*n).choose n : ZMod (p^2))) := by
  rw [← hd]
  conv_rhs =>
    rw [← sub_zero (_ + _ + _), ← reflection_odd_sum (p^2) n]
    unfold franelCoeff logCoeff
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun l hl => ?_
  have h : l ≤ n := Nat.le_of_lt_succ (mem_range.mp hl)
  rw [reflect_choose_symm, reflect_choose_four p n l hn h (harmonicCoeff (p^2))
    (reflection_harmonic_step p hu) hu hp, reflect_weight_pair _ _ _ _ _ hp]
  ring

end Q494



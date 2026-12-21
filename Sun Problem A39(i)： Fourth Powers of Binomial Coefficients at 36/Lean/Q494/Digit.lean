import Q494.DigitChoose
import Q494.DigitCarry
import Q494.DigitSym

namespace Q494

theorem franel_digit (p m n : ℕ) [Fact p.Prime] (hp : 2 < p) (hn : n < p) :
    franelCoeff (p^2) (m*p+n) =
      franelCoeff (p^2) m * (franelCoeff (p^2) n + (p : ZMod (p^2))*(m : ZMod (p^2))*logCoeff (p^2) n) := by
  rw [digit_rows p m n hn]
  unfold franelCoeff
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  refine Eq.trans ?_ (digit_sym p m n j hj')
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [digit_choose p m n j r hp hn hj' (Nat.le_of_lt_succ (Finset.mem_range.mp hr))]

end Q494


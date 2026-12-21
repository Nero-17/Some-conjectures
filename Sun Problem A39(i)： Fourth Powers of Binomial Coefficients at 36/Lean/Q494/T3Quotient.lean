import Q494.T3Sum
import Q494.T3Spec

namespace Q494
open A202750 AddMonoidAlgebra

noncomputable def t3QuotientCT (n : ℕ) : ℚ :=
  let g := t3inv (toL lr_x36) (-1/432 : ℚ) (4,0,0) 1 5 n
  let A := single 0 (1/729 : ℚ) * toL lR1_x36 * g
  let B := single 0 (1/729 : ℚ) * toL lR2_x36 * g
  let C := single 0 (1/729 : ℚ) * toL lR3_x36 * g
  ct ((toL (lL 36) : L ℚ) ^ n * (7 - (th px A + th py B + th pz C)))

theorem t3_quotient_formula (n : ℕ) :
    (Q494.V (n+1) : ℚ) / ((n : ℚ)+1) = t3QuotientCT n := by
  unfold t3QuotientCT
  dsimp only
  apply t3_ct_sum
  exact t3spec n

theorem t3_quotient_integer (n : ℕ) : ∃ z : ℤ, t3QuotientCT n = (z : ℚ) := by
  obtain ⟨z,hz⟩ := V_divisible (n+1) (Nat.succ_pos n)
  refine ⟨z, ?_⟩
  rw [← t3_quotient_formula, hz]
  apply (div_eq_iff (by positivity : (n : ℚ) + 1 ≠ 0)).mpr
  push_cast
  ring

end Q494

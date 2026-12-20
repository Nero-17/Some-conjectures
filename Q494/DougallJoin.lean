import Q494.DougallLhs
import Q494.DougallRhs

namespace Q494
open Finset Polynomial
noncomputable section

def dougallNumerator (n l : ℕ) : ℚ[X] :=
  (X + C (2*(l : ℚ))) * (∏ i ∈ range l, (X + C (i : ℚ))) *
    C ((∏ i ∈ range l, (-(n : ℚ) + i))^3)

def dougallDenominator (n l : ℕ) : ℚ[X] :=
  C (l.factorial : ℚ) * (dougallShift l n)^3

/-- Terminating Rogers–Dougall, after multiplication by the product of denominators. -/
def DougallCleared : Prop := ∀ n : ℕ,
  (∑ l ∈ range (n+1), dougallNumerator n l *
    ((dougallShift n n)^2 * ∏ j ∈ (range (n+1)).erase l, dougallDenominator n j)) =
      X * dougallShift n 0 * dougallShift n (2*n) *
        ∏ j ∈ range (n+1), dougallDenominator n j

theorem paule_schneider_of_dougall (hd : DougallCleared) : PauleSchneider := by
  intro n
  have hv : ((dougallShift n n)^2).eval (-(n : ℚ)) ≠ 0 := by
    rw [eval_pow, dougallShift_den]
    positivity
  have hw : (∏ j ∈ range (n+1), dougallDenominator n j).eval (-(n : ℚ)) ≠ 0 := by
    rw [eval_prod]
    refine prod_ne_zero_iff.mpr fun j _ => ?_
    simp only [dougallDenominator, dougallShift, eval_mul, eval_C, eval_pow, eval_prod,
      eval_add, eval_X, dougall_shift_prod n j]
    positivity
  have he := dougallSlope_clear (-(n : ℚ)) n (dougallNumerator n) (dougallDenominator n)
    (fun l => (dougallShift n n)^2 * ∏ j ∈ (range (n+1)).erase l, dougallDenominator n j)
    (X * dougallShift n 0 * dougallShift n (2*n)) _ _ hv hw
    (by
      intro l hl
      rw [mul_left_comm, mul_prod_erase _ _ hl]) (hd n)
  rw [← dougall_symmetrize n psHarmonic]
  refine Eq.trans ?_ (he.trans (dougall_rhs_quotient n))
  refine sum_congr rfl fun l hl => ?_
  exact (dougall_lhs_slope n l (Nat.le_of_lt_succ (mem_range.mp hl))).symm

end
end Q494

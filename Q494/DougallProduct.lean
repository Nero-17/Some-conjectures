import Q494.DougallJoin

namespace Q494
open Finset Polynomial

theorem dougall_product (n : ℕ) (x : ℚ) (hx : 0 < x)
    (he : (∑ l ∈ range (n+1), (dougallNumerator n l).eval x /
      (dougallDenominator n l).eval x) =
      (X * dougallShift n 0 * dougallShift n (2*n)).eval x / ((dougallShift n n)^2).eval x) :
    (∑ l ∈ range (n+1), dougallNumerator n l * ((dougallShift n n)^2 *
      ∏ j ∈ (range (n+1)).erase l, dougallDenominator n j)).eval x =
    (X * dougallShift n 0 * dougallShift n (2*n) *
      ∏ j ∈ range (n+1), dougallDenominator n j).eval x := by
  have hs (l : ℕ) : 0 < (dougallShift l n).eval x := by
    rw [dougallShift, eval_prod]
    refine prod_pos fun i _ => ?_
    rw [eval_add, eval_X, eval_C]
    positivity
  have hv : ((dougallShift n n)^2).eval x ≠ 0 := by
    rw [eval_pow]
    exact pow_ne_zero _ (hs n).ne'
  have hd (l : ℕ) : (dougallDenominator n l).eval x ≠ 0 := by
    rw [dougallDenominator, eval_mul, eval_C, eval_pow]
    exact mul_ne_zero (by positivity) (pow_ne_zero _ (hs l).ne')
  rw [eval_mul, ← (eq_div_iff hv).mp he, sum_mul, sum_mul]
  change (evalRingHom x) (∑ l ∈ range (n+1), dougallNumerator n l *
    ((dougallShift n n)^2 * ∏ j ∈ (range (n+1)).erase l, dougallDenominator n j)) = _
  rw [map_sum]
  refine sum_congr rfl fun l hl => ?_
  change (dougallNumerator n l * ((dougallShift n n)^2 *
    ∏ j ∈ (range (n+1)).erase l, dougallDenominator n j)).eval x = _
  rw [← mul_prod_erase _ (dougallDenominator n) hl]
  simp only [eval_mul]
  field_simp [hd l]
  <;> ring

end Q494

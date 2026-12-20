import Q494.Defs

namespace Q494
open Finset Polynomial

theorem dougall_factorial_eval (n : ℕ) :
    (∏ i ∈ range n, (-(n : ℚ) + i)) = (-1 : ℚ)^n * n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ']
    have shift : (∏ i ∈ range n, (-((n+1 : ℕ) : ℚ) + ((i+1 : ℕ) : ℚ))) =
        ∏ i ∈ range n, (-(n : ℚ) + i) := by
      apply prod_congr rfl
      intro i _
      push_cast
      ring
    rw [shift, ih, Nat.factorial_succ, pow_succ]
    push_cast
    ring

theorem dougall_rhs_derivative (n : ℕ) :
    (derivative ((X : ℚ[X]) * ∏ i ∈ range n, (X + C (1 + (i : ℚ))))).eval
      (-(n : ℚ)) = (-1 : ℚ)^n * n.factorial := by
  have expand : (X : ℚ[X]) * ∏ i ∈ range n, (X + C (1 + (i : ℚ))) =
      ∏ i ∈ range (n+1), (X + C (i : ℚ)) := by
    rw [prod_range_succ', mul_comm]
    simp only [Nat.cast_zero, map_zero, add_zero, Nat.cast_succ, add_comm (1 : ℚ)]
  rw [expand, prod_range_succ, derivative_mul, derivative_add, derivative_X,
    derivative_C, eval_add, eval_mul, eval_mul, eval_add, eval_X, eval_C]
  simp only [neg_add_cancel, mul_zero, zero_add, add_zero, eval_one, mul_one]
  simp only [eval_prod, eval_add, eval_X, eval_C]
  exact dougall_factorial_eval n

end Q494

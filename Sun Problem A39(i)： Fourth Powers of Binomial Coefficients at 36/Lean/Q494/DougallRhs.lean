import Q494.DougallDerivative
import Q494.DougallClear

namespace Q494
open Finset Polynomial

noncomputable def dougallShift (n k : ℕ) : ℚ[X] :=
  ∏ i ∈ range n, (X + C (1 + (k : ℚ) + i))

private theorem dougall_prod (m n : ℕ) :
    (m.factorial : ℚ) * (∏ i ∈ range n, (1 + (m : ℚ) + i)) =
      ((m+n).factorial : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ← mul_assoc, ih, ← Nat.add_assoc, Nat.factorial_succ]
    push_cast
    ring

theorem dougallShift_eval (n m : ℕ) :
    (m.factorial : ℚ) * (dougallShift n (n+m)).eval (-(n : ℚ)) =
      ((m+n).factorial : ℚ) := by
  unfold dougallShift
  rw [← dougall_prod m n, eval_prod]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [eval_add, eval_X, eval_C, Nat.cast_add]
  ring

theorem dougallShift_den (n : ℕ) :
    (dougallShift n n).eval (-(n : ℚ)) = (n.factorial : ℚ) := by
  simpa using dougallShift_eval n 0

theorem dougallShift_num (n : ℕ) :
    (dougallShift n (2*n)).eval (-(n : ℚ)) =
      ((2*n).choose n : ℚ) * n.factorial := by
  have h := dougallShift_eval n n
  rw [← two_mul] at h
  have hc := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n = n by omega] at hc
  apply mul_left_cancel₀ (show (n.factorial : ℚ) ≠ 0 by positivity)
  rw [h, ← hc, Nat.cast_mul, Nat.cast_mul]
  ring

theorem dougall_zero_factor (n : ℕ) :
    (X * dougallShift n 0).eval (-(n : ℚ)) = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    unfold dougallShift
    rw [prod_range_succ, eval_mul, eval_mul, eval_add, eval_X, eval_C]
    push_cast
    ring

theorem dougall_rhs_quotient (n : ℕ) :
    let A := X * dougallShift n 0 * dougallShift n (2*n)
    let B := dougallShift n n ^ 2
    let x := -(n : ℚ)
    dougallSlope x A B = (-1 : ℚ)^n * (2*n).choose n := by
  dsimp only [dougallSlope]
  have hd : (derivative (X * dougallShift n 0)).eval (-(n : ℚ)) =
      (-1 : ℚ)^n * n.factorial := by
    simpa only [dougallShift, Nat.cast_zero, add_zero] using dougall_rhs_derivative n
  rw [derivative_mul, eval_add, eval_mul, hd, eval_mul, dougall_zero_factor,
    eval_mul, dougall_zero_factor, eval_pow, dougallShift_den, dougallShift_num]
  have h : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  <;> ring

end Q494


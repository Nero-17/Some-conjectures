import Q494.Defs

namespace Q494
open Finset Polynomial

noncomputable def dougallSlope (x : ℚ) (a b : ℚ[X]) : ℚ :=
  ((derivative a).eval x * b.eval x - a.eval x * (derivative b).eval x) / (b.eval x)^2

theorem dougallSlope_cancel (x : ℚ) (a b c : ℚ[X])
    (hb : b.eval x ≠ 0) (hc : c.eval x ≠ 0) :
    dougallSlope x (a*c) (b*c) = dougallSlope x a b := by
  simp only [dougallSlope, derivative_mul, eval_add, eval_mul]
  field_simp
  ring

theorem dougallSlope_sum (x : ℚ) (n : ℕ) (a : ℕ → ℚ[X]) (b : ℚ[X]) :
    dougallSlope x (∑ l ∈ range (n+1), a l) b =
      ∑ l ∈ range (n+1), dougallSlope x (a l) b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (fun l => dougallSlope x (a l) b), ← ih]
    simp only [dougallSlope, map_add, eval_add]
    ring

theorem dougall_choose_eval (n l : ℕ) (hl : l ≤ n) :
    (∏ i ∈ range l, (-(n : ℚ) + i)) = (-1 : ℚ)^l * l.factorial * n.choose l := by
  have he : (∏ i ∈ range l, (-(n : ℚ) + i)) =
      (-1 : ℚ)^l * (n.descFactorial l : ℚ) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [prod_range_succ, ih (by omega), Nat.descFactorial_succ, Nat.cast_mul,
        Nat.cast_sub (by omega : l ≤ n), pow_succ]
      ring
  rw [he, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

theorem dougallSlope_clear (x : ℚ) (n : ℕ) (a b c : ℕ → ℚ[X]) (u v w : ℚ[X])
    (hv : v.eval x ≠ 0) (hw : w.eval x ≠ 0)
    (hden : ∀ l ∈ range (n+1), b l * c l = v*w)
    (hsum : (∑ l ∈ range (n+1), a l * c l) = u*w) :
    (∑ l ∈ range (n+1), dougallSlope x (a l) (b l)) = dougallSlope x u v := by
  rw [← dougallSlope_cancel x u v w hv hw, ← hsum, dougallSlope_sum]
  refine sum_congr rfl fun l hl => ?_
  have he := hden l hl
  have hz : (b l).eval x * (c l).eval x ≠ 0 := by
    rw [← eval_mul, he, eval_mul]
    exact mul_ne_zero hv hw
  rw [← he]
  exact (dougallSlope_cancel x _ _ _ (left_ne_zero_of_mul hz)
    (right_ne_zero_of_mul hz)).symm

end Q494

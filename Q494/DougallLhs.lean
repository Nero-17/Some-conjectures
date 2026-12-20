import Q494.DougallClear
import Q494.ReflectDougall

namespace Q494
open Finset Polynomial

theorem dougall_prod_deriv (x : ℚ) (a : ℕ → ℚ) (l : ℕ)
    (h : ∀ i < l, x + a i ≠ 0) :
    (derivative (∏ i ∈ range l, (X + C (a i)))).eval x =
      (∏ i ∈ range l, (x + a i)) * ∑ i ∈ range l, (x + a i)⁻¹ := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [prod_range_succ, derivative_mul, eval_add, eval_mul, eval_mul,
      ih (fun i hi => h i (by omega)), derivative_add, derivative_X, derivative_C,
      prod_range_succ, sum_range_succ]
    simp only [eval_prod, eval_add, eval_X, eval_C, eval_one, eval_zero]
    rw [mul_add ( (∏ i ∈ range l, (x + a i)) * (x + a l)),
      mul_assoc _ (x + a l) (x + a l)⁻¹, mul_inv_cancel₀ (h l (by omega))]
    ring

theorem dougall_neg_sum (n l : ℕ) (hl : l ≤ n) :
    (∑ i ∈ range l, (-(n : ℚ) + i)⁻¹) = psHarmonic (n-l) - psHarmonic n := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hs : psHarmonic (n-l) = psHarmonic (n-(l+1)) + ((n : ℚ)-l)⁻¹ := by
      unfold psHarmonic
      rw [show n-l = n-(l+1)+1 by omega, sum_range_succ,
        show n-(l+1)+1 = n-l by omega, Nat.cast_sub (by omega : l ≤ n)]
    rw [sum_range_succ, ih (by omega), hs, show -(n : ℚ) + l = -((n : ℚ)-l) by ring,
      inv_neg]
    ring

theorem dougall_shift_prod (n l : ℕ) :
    (∏ i ∈ range l, (-(n : ℚ) + (1 + (n : ℚ) + i))) = l.factorial := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

theorem dougall_lhs_slope (n l : ℕ) (hl : l ≤ n) :
    dougallSlope (-(n : ℚ))
      ((X + C (2*(l : ℚ))) * (∏ i ∈ range l, (X + C (i : ℚ))) *
        C ((∏ i ∈ range l, (-(n : ℚ) + i))^3))
      (C (l.factorial : ℚ) * (∏ i ∈ range l, (X + C (1 + (n : ℚ) + i)))^3) =
      (n.choose l : ℚ)^4 *
        (1 + ((n : ℚ)-2*l)*(psHarmonic n-psHarmonic (n-l)+3*psHarmonic l)) := by
  have ha := dougall_prod_deriv (-(n : ℚ)) (fun i => (i : ℚ)) l (by
    intro i hi
    have lt : (i : ℚ) < n := by exact_mod_cast (show i < n by omega)
    linarith)
  have hb := dougall_prod_deriv (-(n : ℚ)) (fun i => 1 + (n : ℚ) + i) l (by
    intro i _
    have h : (0 : ℚ) ≤ i := by positivity
    linarith)
  have hs : (∑ i ∈ range l, (-(n : ℚ) + (1 + (n : ℚ) + i))⁻¹) = psHarmonic l := by
    unfold psHarmonic
    apply sum_congr rfl
    intro i _
    rw [Nat.cast_succ]
    congr 1
    ring
  have hf : (l.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
  unfold dougallSlope
  simp only [derivative_mul, derivative_add, derivative_X, derivative_C, derivative_pow]
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_zero, eval_one,
    eval_prod, ha, hb, hs, dougall_neg_sum n l hl, dougall_shift_prod n l,
    dougall_choose_eval n l hl, eval_natCast]
  have hsign : (-1 : ℚ)^l = 1 ∨ (-1 : ℚ)^l = -1 := by
    rcases Nat.even_or_odd l with h | h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  rcases hsign with h | h <;> rw [h] <;> norm_num <;> field_simp <;> ring
end Q494


import Q494.DougallJoin

namespace Q494
open Finset Polynomial
noncomputable section

def dougallRising (a : ℚ) (k : ℕ) : ℚ := ∏ i ∈ range k, (a + (i : ℚ))

/-- Terminating very-well-poised Dougall sum with upper parameters
    a, 1+a/2, b, c, -n and lower parameters a/2, 1+a-b, 1+a-c, 1+a+n. -/
def DougallFiveFour : Prop :=
  ∀ (n : ℕ) (a b c : ℚ), 0 < a → b ≤ 0 → c ≤ 0 →
    (∑ l ∈ range (n+1),
      (dougallRising a l * dougallRising (1+a/2) l * dougallRising b l *
        dougallRising c l * dougallRising (-(n : ℚ)) l) /
      ((l.factorial : ℚ) * dougallRising (a/2) l * dougallRising (1+a-b) l *
        dougallRising (1+a-c) l * dougallRising (1+a+n) l)) =
      dougallRising (1+a) n * dougallRising (1+a-b-c) n /
        (dougallRising (1+a-b) n * dougallRising (1+a-c) n)

theorem dougallRising_pos (a : ℚ) (ha : 0 < a) (l : ℕ) : 0 < dougallRising a l := by
  unfold dougallRising
  exact prod_pos fun i _ => by positivity

theorem dougall_half_shift (x : ℚ) (l : ℕ) :
    x * dougallRising (1+x/2) l = (x+2*(l : ℚ)) * dougallRising (x/2) l := by
  induction l with
  | zero => simp [dougallRising]
  | succ l ih =>
    unfold dougallRising at ih ⊢
    rw [prod_range_succ, prod_range_succ, ← mul_assoc, ih, Nat.cast_succ]
    ring

theorem dougall_shift_value (x : ℚ) (l k : ℕ) :
    (dougallShift l k).eval x = dougallRising (1+x+k) l := by
  simp only [dougallShift, dougallRising, eval_prod, eval_add, eval_X, eval_C]
  refine prod_congr rfl fun i _ => ?_
  ring

set_option maxHeartbeats 800000 in
theorem dougall_special (hd : DougallFiveFour) (n : ℕ) (x : ℚ) (hx : 0 < x) :
    (∑ l ∈ range (n+1), (dougallNumerator n l).eval x / (dougallDenominator n l).eval x) =
      (X * dougallShift n 0 * dougallShift n (2*n)).eval x /
        ((dougallShift n n)^2).eval x := by
  have h := congrArg (fun z : ℚ => x*z)
    (hd n x (-(n : ℚ)) (-(n : ℚ)) hx (by simp) (by simp))
  dsimp only at h
  rw [mul_sum] at h
  simp only [sub_neg_eq_add] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun l _ => ?_
    simp only [dougallNumerator, dougallDenominator, eval_mul, eval_add, eval_X,
      eval_C, eval_prod, eval_pow, dougall_shift_value]
    change (x+2*(l : ℚ)) * dougallRising x l * dougallRising (-(n : ℚ)) l ^ 3 /
      ((l.factorial : ℚ) * dougallRising (1+x+n) l ^ 3) = _
    have hh := (dougallRising_pos (x/2) (by positivity) l).ne'
    have hs := (dougallRising_pos (1+x+n) (by positivity) l).ne'
    have hf : (l.factorial : ℚ) ≠ 0 := by positivity
    rw [← mul_div_assoc]
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    linear_combination -dougallRising x l * dougallRising (-(n : ℚ)) l ^ 3 *
      (l.factorial : ℚ) * dougallRising (1+x+n) l ^ 3 * dougall_half_shift x l
  · simp only [eval_mul, eval_X, eval_pow, dougall_shift_value, Nat.cast_zero, add_zero]
    rw [show 1+x+(n : ℚ)+n = 1+x+((2*n : ℕ) : ℚ) by push_cast; ring]
    rw [pow_two, ← mul_div_assoc, ← mul_assoc]

end
end Q494

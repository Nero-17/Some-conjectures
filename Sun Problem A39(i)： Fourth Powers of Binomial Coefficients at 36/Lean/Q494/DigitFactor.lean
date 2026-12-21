import Q494.T2Transport

namespace Q494

def digitRem (p m n : ℕ) : ℕ :=
  (∏ k ∈ Finset.range m, ∏ i ∈ Finset.range (p-1), (k*p+(i+1))) *
    ∏ i ∈ Finset.range n, (m*p+(i+1))

private theorem digit_tail_factorial (a n : ℕ) :
    (a+n).factorial = a.factorial * ∏ i ∈ Finset.range n, (a+(i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, Nat.factorial_succ, ih, Finset.prod_range_succ]
    ring

private theorem digit_factorial (p m n : ℕ) (hp : 2 < p) :
    (m*p+n).factorial = p^m * m.factorial * digitRem p m n := by
  have hb : (m*p).factorial = p^m * m.factorial *
      (∏ k ∈ Finset.range m, ∏ i ∈ Finset.range (p-1), (k*p+(i+1))) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, digit_tail_factorial, ih, Finset.prod_range_succ,
        pow_succ, Nat.factorial_succ]
      have h : (∏ i ∈ Finset.range p, (m*p+(i+1))) =
          (∏ i ∈ Finset.range (p-1), (m*p+(i+1))) * (m*p+p) := by
        simpa only [show p-1+1 = p by omega] using
          (Finset.prod_range_succ (fun i : ℕ => m*p+(i+1)) (p-1))
      rw [h]
      ring
  rw [digit_tail_factorial, hb, digitRem, mul_assoc (p^m * m.factorial)]

theorem digit_factor (p m n j r : ℕ) (hp : 2 < p) (hj : j ≤ m) (hr : r ≤ n) :
    (m*p+n).choose (j*p+r) * digitRem p j r * digitRem p (m-j) (n-r) =
      m.choose j * digitRem p m n := by
  have hle := Nat.add_le_add (Nat.mul_le_mul_right p hj) hr
  have hd : m*p+n-(j*p+r) = (m-j)*p+(n-r) := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right p hj
    omega
  have hc := Nat.choose_mul_factorial_mul_factorial hle
  rw [hd, digit_factorial p j r hp, digit_factorial p (m-j) (n-r) hp,
    digit_factorial p m n hp] at hc
  have he : p^j * p^(m-j) = p^m := by rw [← pow_add, Nat.add_sub_of_le hj]
  apply Nat.mul_right_cancel (show 0 < p^m * j.factorial * (m-j).factorial from
    Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (Nat.factorial_pos _))
      (Nat.factorial_pos _))
  calc
    _ = (m*p+n).choose (j*p+r) * (p^j * j.factorial * digitRem p j r) *
        (p^(m-j) * (m-j).factorial * digitRem p (m-j) (n-r)) := by
          rw [← he]
          ring
    _ = p^m * m.factorial * digitRem p m n := hc
    _ = p^m * (m.choose j * j.factorial * (m-j).factorial) * digitRem p m n := by
      rw [Nat.choose_mul_factorial_mul_factorial hj]
    _ = _ := by ring

end Q494

import Mathlib

namespace Q494

theorem pChoose_step (n j : ℕ) :
    ((j : ℤ)+1)*(n.choose (j+1) : ℤ) = ((n : ℤ)-j)*(n.choose j : ℤ) := by
  induction n generalizing j with
  | zero =>
    cases j <;> simp
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      have h := ih (j+1)
      rw [Nat.cast_add, Nat.cast_one] at h
      rw [Nat.choose_succ_succ n (j+1), Nat.choose_succ_succ n j]
      push_cast
      linear_combination h + ih j

theorem pChoose_down (n j : ℕ) :
    ((n : ℤ)+1)*(n.choose j : ℤ) =
      ((n : ℤ)+1-j)*((n+1).choose j : ℤ) := by
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.choose_succ_succ n j]
    push_cast
    linear_combination pChoose_step n j

end Q494

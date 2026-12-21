import Mathlib

namespace Q494

def S (k : ℕ) : ℤ :=
  Finset.sum (Finset.range (k + 1)) (fun j =>
    ((Nat.choose k j : ℤ)^4) * (36 : ℤ)^j)

def V (n : ℕ) : ℤ :=
  Finset.sum (Finset.range n) (fun k => ((8 : ℤ) * k + 7) * S k)

theorem S_zero : S 0 = 1 := by
  simp [S]

theorem V_one : V 1 = 7 := by
  norm_num [V, S]

theorem V_four : V 4 = 4834660 := by
  norm_num [V, S, Finset.sum_range_succ]

theorem V_four_divisible : (4 : ℤ) ∣ V 4 := by
  norm_num [V, S, Finset.sum_range_succ]

end Q494

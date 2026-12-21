import ProbeSeed

namespace Sun.Sieve

set_option maxRecDepth 100000

theorem la_lane (a i : Nat) : lane a i = a / 2 ^ (32 * i) % 2 ^ 32 := by
  unfold lane
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 32

/-- When the top bit in each input lane is clear, no lower lane contributes a carry. -/
theorem lane_add (a b i : Nat) (ha : ∀ j ≤ i, lane a j < 2 ^ 31)
    (hb : ∀ j ≤ i, lane b j < 2 ^ 31) :
    lane (a + b) i = lane a i + lane b i := by
  have hs : ∀ j ≤ i,
      a / 2 ^ (32 * j) % 2 ^ 32 + b / 2 ^ (32 * j) % 2 ^ 32 < 2 ^ 32 := by
    intro j hj
    rw [← la_lane, ← la_lane]
    exact Nat.add_lt_add (ha j hj) (hb j hj)
  have hd : ∀ k ≤ i,
      (a + b) / 2 ^ (32 * k) = a / 2 ^ (32 * k) + b / 2 ^ (32 * k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hki := Nat.le_of_succ_le hk
      rw [Nat.mul_succ 32 k, Nat.pow_add, ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      rw [ih hki, Nat.add_div (Nat.two_pow_pos 32),
        if_neg (Nat.not_le_of_gt (hs k hki)), Nat.add_zero]
  simp only [la_lane]
  rw [hd i (Nat.le_refl i), Nat.add_mod, Nat.mod_eq_of_lt (hs i (Nat.le_refl i))]

end Sun.Sieve




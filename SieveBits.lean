import ProbeSeed

namespace Sun.Sieve

theorem readBit_spec (a i : Nat) : readBit a i = (a.testBit i).toNat := by
  rw [readBit, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]

theorem sb_mask : laneMask = 2 ^ 32 - 1 := by
  rw [laneMask, Nat.shiftLeft_eq, Nat.one_mul]

theorem sb_modulus : modulus = 2 ^ width := by
  rw [modulus, Nat.shiftLeft_eq, Nat.one_mul]

theorem sb_lane_full (a i k : Nat) :
    (lane a i).testBit k = (decide (k < 32) && a.testBit (32 * i + k)) := by
  rw [lane, sb_mask, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]

theorem lane_bit (a i k : Nat) (hk : k < 32) :
    (lane a i).testBit k = a.testBit (32 * i + k) := by
  rw [sb_lane_full]
  simp only [hk, decide_true, Bool.true_and]

theorem lane_lt (a i : Nat) : lane a i < 2 ^ 32 := by
  rw [lane, sb_mask, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos 32)

theorem lane_shr (a i s : Nat) : lane (a >>> (32 * s)) i = lane a (i + s) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [sb_lane_full, sb_lane_full, Nat.testBit_shiftRight,
    show 32 * s + (32 * i + k) = 32 * (i + s) + k by omega]

theorem lane_mod (a i : Nat) (hi : i < 317515) : lane (a % modulus) i = lane a i := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [sb_lane_full, sb_lane_full, sb_modulus, Nat.testBit_mod_two_pow]
  by_cases hk : k < 32
  · have h : 32 * i + k < width := by unfold width; omega
    simp only [h, decide_true, Bool.true_and]
  · simp only [hk, decide_false, Bool.false_and]

theorem lane_shl_zero (a : Nat) : lane (a <<< 32) 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [sb_lane_full, Nat.zero_testBit, Nat.testBit_shiftLeft]
  by_cases hk : k < 32
  · have h : ¬ (32 * 0 + k ≥ 32) := by omega
    simp only [h, decide_false, Bool.false_and, Bool.and_false]
  · simp only [hk, decide_false, Bool.false_and]

theorem lane_shl_succ (a i : Nat) : lane (a <<< 32) (i + 1) = lane a i := by
  apply Nat.eq_of_testBit_eq
  intro k
  have h : 32 * (i + 1) + k ≥ 32 := by omega
  rw [sb_lane_full, sb_lane_full, Nat.testBit_shiftLeft,
    show 32 * (i + 1) + k - 32 = 32 * i + k by omega]
  simp only [h, decide_true, Bool.true_and]

end Sun.Sieve

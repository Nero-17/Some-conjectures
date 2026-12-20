import SieveBits

namespace Sun.Sieve

private theorem sm_U_split (i : Nat) (hi : i < 317515) :
    lane U i = (lane (U <<< 32) i ||| lane 1 i) := by
  have h : U = (1 + (U <<< 32)) % modulus := raw_check.2.2.2.2.1
  calc
    lane U i = lane ((1 + (U <<< 32)) % modulus) i :=
      congrArg (fun a => lane a i) h
    _ = lane (1 + (U <<< 32)) i := lane_mod _ i hi
    _ = _ := by
      rw [Nat.add_comm 1, Nat.shiftLeft_add_eq_or_of_lt (by decide : 1 < 2^32) U]
      unfold lane
      rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]

theorem U_lane (i : Nat) (hi : i < 317515) : lane U i = 1 := by
  induction i with
  | zero =>
    have h : lane 1 0 = 1 := by decide
    rw [sm_U_split 0 hi, lane_shl_zero, Nat.zero_or, h]
  | succ i ih =>
    have h : lane 1 (i + 1) = 0 := by
      unfold lane
      rw [Nat.shiftRight_eq_zero 1 (32 * (i + 1)) (Nat.one_lt_two_pow (by omega)),
        Nat.zero_and]
    rw [sm_U_split _ hi, lane_shl_succ, h, Nat.or_zero]
    exact ih (by omega)

theorem top_guard (a i : Nat) (h : (a &&& top) = 0) (hi : i < 317515) :
    lane a i < 2^31 := by
  have hu : U.testBit (32 * i) = true := by
    have hb := lane_bit U i 0 (by decide)
    rw [U_lane i hi, Nat.testBit_one_zero, Nat.add_zero] at hb
    exact hb.symm
  have ht : top.testBit (32 * i + 31) = true := by
    have hle : 32 * i + 31 ≥ 31 := Nat.le_add_left _ _
    simp only [top, Nat.testBit_shiftLeft, hle, decide_true, Nat.add_sub_cancel,
      hu, Bool.and_true]
  apply Nat.lt_of_not_le
  intro hle
  have hb := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hle (lane_lt a i)
  rw [lane_bit a i 31 (by decide)] at hb
  have bad : (a &&& top).testBit (32 * i + 31) = true := by
    rw [Nat.testBit_and, hb, ht, Bool.true_and]
  rw [h, Nat.zero_testBit] at bad
  contradiction

theorem picked_lane (a r i : Nat) (hi : i < 317515) :
    lane ((a >>> r) &&& U) i = (a.testBit (32 * i + r)).toNat := by
  calc
    lane ((a >>> r) &&& U) i = (((a >>> r) >>> (32 * i)) &&& lane U i) := by
      unfold lane
      rw [Nat.shiftRight_and_distrib, Nat.and_assoc]
    _ = _ := by
      rw [U_lane i hi, Nat.and_one_is_mod, ← Nat.shiftRight_add,
        Nat.add_comm r, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]

end Sun.Sieve


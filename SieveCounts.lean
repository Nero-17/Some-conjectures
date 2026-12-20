import SieveMasks
import SieveLaneAdd
import SieveCoverage
import Mathlib.NumberTheory.PrimeCounting

namespace Sun.Sieve

theorem T_guard (r i : Nat) (hr : r ≤ 32) (hi : i < 317515) :
    lane (T r) i < 2 ^ 31 := by
  apply top_guard _ _ _ hi
  cases r with
  | zero => exact raw_check.2.2.2.2.2.2.1
  | succ r => exact (row_of_rows (r := r) hr raw_check.1).2.2

private theorem bit_small (b : Bool) : b.toNat < 2 ^ 31 := by
  cases b <;> decide

private theorem bit_count (x : Nat) (hx : x ≤ limit) :
    (P.testBit x).toNat = if Nat.Prime x then 1 else 0 := by
  by_cases hp : Nat.Prime x
  · rw [(P_spec x).mpr ⟨hx, hp⟩, if_pos hp] <;> rfl
  · have hb : P.testBit x = false := by
      cases he : P.testBit x with
      | false => rfl
      | true => exact False.elim (hp ((P_spec x).mp he).2)
    rw [hb, if_neg hp] <;> rfl

private theorem T_step (r i : Nat) (hr : r < 32) (hi : i < 317515) :
    lane (T (r + 1)) i = lane (T r) i + (P.testBit (32 * i + r)).toNat := by
  have ha : ∀ j ≤ i, lane (T r) j < 2 ^ 31 :=
    fun j hj => T_guard r j (Nat.le_of_lt hr) (Nat.lt_of_le_of_lt hj hi)
  have hb : ∀ j ≤ i, lane (primeLane r) j < 2 ^ 31 := by
    intro j hj
    rw [primeLane, picked_lane P r j (Nat.lt_of_le_of_lt hj hi)]
    exact bit_small _
  rw [T, lane_add _ _ i ha hb, primeLane, picked_lane P r i hi]

/-- At step r the lane counts primes strictly below 32i+r. -/
private theorem T_row (i : Nat) (hi : i < 317515)
    (h0 : lane (T 0) i = Nat.count Nat.Prime (32 * i)) :
    ∀ r : Nat, r ≤ 32 → 32 * i + r ≤ limit + 1 →
      lane (T r) i = Nat.count Nat.Prime (32 * i + r) := by
  intro r
  induction r with
  | zero => exact fun _ _ => h0
  | succ r ih =>
    intro hr hx
    have h : 32 * i + r ≤ limit := Nat.le_of_succ_le_succ hx
    have hmain : lane (T (r + 1)) i = Nat.count Nat.Prime (32 * i + (r + 1)) := by
      have hstep := T_step r i hr hi
      have hprev := ih (Nat.le_of_succ_le hr) (Nat.le_trans h (Nat.le_succ limit))
      rw [hstep, hprev, Nat.add_succ, Nat.count_succ, bit_count _ h]
    convert hmain using 1 <;> omega
/-- The last count in the preceding lane supplies the first count in the next. -/
private theorem T_start (i : Nat) (hi : i < 317515) :
    lane (T 0) i = Nat.count Nat.Prime (32 * i) := by
  have h0 : T 0 = (T 32 <<< 32) % modulus := raw_check.2.2.2.2.2.1
  induction i with
  | zero =>
    rw [h0, lane_mod _ 0 hi, lane_shl_zero, Nat.mul_zero, Nat.count_zero]
  | succ i ih =>
    rw [h0, lane_mod _ (i + 1) hi, lane_shl_succ, Nat.mul_succ]
    have hj : i < 317515 := by omega
    exact T_row i hj (ih hj) 32 (Nat.le_refl _) (by unfold limit; omega)

theorem T_count (r i : Nat) (hr : r < 32) (hi : i < 317515)
    (hx : 32 * i + r ≤ limit) :
    lane (T (r + 1)) i = Nat.primeCounting (32 * i + r) := by
  exact T_row i hi (T_start i hi) (r + 1) hr (Nat.succ_le_succ hx)

end Sun.Sieve




import SieveY
import SieveZ

namespace Sun.Sieve

/-- Projection onto the selected lane leaves the exact nonnegative remainder. -/
theorem selected_lane (r i : Nat) (hr : r < 32) (hx : 32*i+r ≤ 8960453)
    (hp : Nat.Prime (32*i+r)) :
    lane (F r) i + (Nat.primeCounting (32*i+r) +
      Nat.primeCounting (32*i+r+1200000) + 5) =
      2 * Nat.primeCounting (32*i+r+600000) := by
  have hrow : Row r := row_of_rows hr raw_check.1
  have hf : ∀ j ≤ i, lane (F r) j < 2^31 := by
    intro j hj
    exact top_guard (F r) j hrow.2.1 (by omega)
  have hy : ∀ j ≤ i, lane (Y r) j < 2^31 := by
    intro j hj
    exact Y_bound r j hr (by omega)
  have he : lane (F r + Y r) i = lane (Z r) i :=
    congrArg (fun a => lane a i) hrow.1
  rw [lane_add (F r) (Y r) i hf hy, Y_lane r i hr hx, Q_prime r i hx hp,
    Z_lane r i hr hx] at he
  omega

theorem all_ge (p : Nat) (hp : p.Prime) (hx : p ≤ 8960453) :
    Nat.primeCounting p + Nat.primeCounting (p+1200000) + 5 ≤
    2 * Nat.primeCounting (p+600000) := by
  have he : 32 * (p / 32) + p % 32 = p := Nat.div_add_mod p 32
  have h := selected_lane (p % 32) (p / 32) (Nat.mod_lt _ (by decide))
    (by rw [he]; exact hx) (by rw [he]; exact hp)
  rw [he] at h
  rw [← h]
  exact Nat.le_add_left _ _

end Sun.Sieve

import SieveScale
import SieveWindow

namespace Sun.Sieve

theorem Z_lane (r i : Nat) (hr : r < 32) (hx : 32*i+r ≤ 8960453) :
    lane (Z r) i = 2^26 + 2 * Nat.primeCounting (32*i+r+600000) := by
  have hshift : ∀ j ≤ i, 2^26 * lane U j < 2^31 := by
    intro j hj
    rw [U_lane j (by omega)]
    decide
  have hdouble : ∀ j ≤ i, 2 * lane (T (r+1) >>> 600000) j < 2^31 := by
    have hsmall (n : Nat) (hn : n < 2^24) : 2 * n < 2^31 := by omega
    intro j hj
    exact hsmall _ (window_bound r j 18750 hr (by omega) (by decide))
  have hleft : ∀ j ≤ i, lane (U <<< 26) j < 2^31 := by
    intro j hj
    rw [lane_shl 26 U j (fun k hk => hshift k (Nat.le_trans hk hj))]
    exact hshift j hj
  have hright : ∀ j ≤ i, lane (2 * (T (r+1) >>> 600000)) j < 2^31 := by
    intro j hj
    rw [lane_mul 2 _ j (fun k hk => hdouble k (Nat.le_trans hk hj))]
    exact hdouble j hj
  have hcount : lane (T (r+1) >>> 600000) i =
      Nat.primeCounting (32*i+r+600000) :=
    window_count r i 18750 hr hx (by decide)
  unfold Z
  rw [lane_add _ _ i hleft hright, lane_shl 26 U i hshift,
    lane_mul 2 _ i hdouble, U_lane i (by omega), Nat.mul_one, hcount]

end Sun.Sieve

import SieveScale
import SieveWindow

namespace Sun.Sieve

set_option maxHeartbeats 1200000

private theorem sy_pack (a b c d i : Nat)
    (ha : ∀ j ≤ i, lane a j < 2^24)
    (hb : ∀ j ≤ i, lane b j < 2^24)
    (hc : ∀ j ≤ i, lane c j = 1)
    (hd : ∀ j ≤ i, lane d j ≤ 1) :
    lane (a + b + 5*c + (d <<< 26)) i =
      lane a i + lane b i + 5 + 2^26 * lane d i ∧
    lane (a + b + 5*c + (d <<< 26)) i < 2^31 := by
  have hab (j : Nat) (hj : j ≤ i) :
      lane (a+b) j = lane a j + lane b j :=
    lane_add a b j
      (fun k hk => Nat.lt_trans (ha k (hk.trans hj)) (by decide))
      (fun k hk => Nat.lt_trans (hb k (hk.trans hj)) (by decide))
  have h5 (j : Nat) (hj : j ≤ i) : lane (5*c) j = 5 := by
    have h : ∀ k ≤ j, 5 * lane c k < 2^31 := by
      intro k hk
      rw [hc k (hk.trans hj)]
      decide
    rw [lane_mul 5 c j h, hc j hj]
  have hbase (j : Nat) (hj : j ≤ i) :
      lane (a+b+5*c) j = lane a j + lane b j + 5 := by
    have h1 : ∀ k ≤ j, lane (a+b) k < 2^31 := by
      intro k hk
      rw [hab k (hk.trans hj)]
      have hka := ha k (hk.trans hj)
      have hkb := hb k (hk.trans hj)
      omega
    have h2 : ∀ k ≤ j, lane (5*c) k < 2^31 := by
      intro k hk
      rw [h5 k (hk.trans hj)]
      decide
    rw [lane_add (a+b) (5*c) j h1 h2, hab j hj, h5 j hj]
  have hleft : ∀ j ≤ i, lane (a+b+5*c) j < 2^31 := by
    intro j hj
    rw [hbase j hj]
    have hja := ha j hj
    have hjb := hb j hj
    omega
  have hmul : ∀ j ≤ i, 2^26 * lane d j < 2^31 := by
    intro j hj
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (2^26) (hd j hj)) (by decide)
  have hright : ∀ j ≤ i, lane (d <<< 26) j < 2^31 := by
    intro j hj
    rw [lane_shl 26 d j (fun k hk => hmul k (hk.trans hj))]
    exact hmul j hj
  rw [lane_add (a+b+5*c) (d <<< 26) i hleft hright,
    hbase i (Nat.le_refl i), lane_shl 26 d i hmul]
  refine ⟨rfl, ?_⟩
  have hai := ha i (Nat.le_refl i)
  have hbi := hb i (Nat.le_refl i)
  have hdi := hd i (Nat.le_refl i)
  omega

private theorem sy_eval (r i : Nat) (hr : r < 32) (hx : 32*i+r ≤ 8960453) :
    lane (Y r) i =
      lane (T (r+1)) i + lane (T (r+1) >>> 1200000) i + 5 + 2^26 * lane (Q r) i ∧
    lane (Y r) i < 2^31 := by
  apply sy_pack (T (r+1)) (T (r+1) >>> 1200000) U (Q r) i
  · intro j hj
    simpa only [Nat.mul_zero, Nat.shiftRight_zero] using
      window_bound r j 0 hr (by omega) (by decide)
  · intro j hj
    exact window_bound r j 37500 hr (by omega) (by decide)
  · intro j hj
    exact U_lane j (by omega)
  · intro j hj
    unfold Q
    rw [picked_lane X r j (by omega)]
    cases X.testBit (32*j+r) <;> decide

theorem Y_lane (r i : Nat) (hr : r < 32) (hx : 32*i+r ≤ 8960453) :
    lane (Y r) i = Nat.primeCounting (32*i+r) +
      Nat.primeCounting (32*i+r+1200000) + 5 + 2^26 * lane (Q r) i := by
  have h0 : lane (T (r+1)) i = Nat.primeCounting (32*i+r) := by
    simpa only [Nat.mul_zero, Nat.add_zero, Nat.shiftRight_zero] using
      window_count r i 0 hr hx (by decide)
  have h2 : lane (T (r+1) >>> 1200000) i = Nat.primeCounting (32*i+r+1200000) :=
    window_count r i 37500 hr hx (by decide)
  rw [(sy_eval r i hr hx).1, h0, h2]

theorem Y_bound (r i : Nat) (hr : r < 32) (hx : 32*i+r ≤ 8960453) :
    lane (Y r) i < 2^31 :=
  (sy_eval r i hr hx).2

end Sun.Sieve

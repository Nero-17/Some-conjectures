import SieveCounts
import Mathlib.NumberTheory.PrimeCounting

namespace Sun.Sieve

theorem window_count (r i s : Nat) (hr : r < 32) (hx : 32*i+r ≤ 8960453)
    (hs : s ≤ 37500) :
    lane (T (r+1) >>> (32*s)) i = Nat.primeCounting (32*i+r+32*s) := by
  rw [lane_shr, T_count r (i+s) hr (by omega) (by unfold limit; omega)]
  exact congrArg Nat.primeCounting (by omega)

theorem window_bound (r i s : Nat) (hr : r < 32) (hx : 32*i+r ≤ 8960453)
    (hs : s ≤ 37500) :
    lane (T (r+1) >>> (32*s)) i < 2^24 := by
  rw [window_count r i s hr hx hs]
  exact Nat.lt_of_le_of_lt (Nat.count_le (n := 32*i+r+32*s+1) Nat.Prime) (by omega)

private theorem window_bit (a k j : Nat) (hj : j < k) (ha : a.testBit j = true) :
    (a % (1 <<< k)).testBit j = true := by
  simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow, decide_eq_true hj,
    ha, Bool.true_and]

theorem Q_prime (r i : Nat) (hx : 32*i+r ≤ 8960453)
    (hp : Nat.Prime (32*i+r)) : lane (Q r) i = 1 := by
  have hP := (P_spec (32*i+r)).mpr ⟨by unfold limit; omega, hp⟩
  have hX : X.testBit (32*i+r) = true :=
    window_bit P 8960454 (32*i+r) (by omega) hP
  exact (picked_lane X r i (by omega)).trans (congrArg Bool.toNat hX)

end Sun.Sieve

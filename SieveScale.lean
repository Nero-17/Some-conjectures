import SieveLaneAdd
import SieveBits

namespace Sun.Sieve

theorem lane_mul (k a i : Nat) (h : ∀ j ≤ i, k * lane a j < 2^31) :
    lane (k * a) i = k * lane a i := by
  induction k generalizing i with
  | zero => simp only [Nat.zero_mul, lane, Nat.zero_shiftRight, Nat.zero_and]
  | succ k ih =>
    have bound (j : Nat) (hj : j ≤ i) : k * lane a j + lane a j < 2^31 := by
      rw [← Nat.succ_mul]
      exact h j hj
    have prev (j : Nat) (hj : j ≤ i) : k * lane a j < 2^31 :=
      Nat.lt_of_add_right_lt (bound j hj)
    have ha (j : Nat) (hj : j ≤ i) : lane a j < 2^31 :=
      Nat.lt_of_add_left_lt (bound j hj)
    have hka (j : Nat) (hj : j ≤ i) : lane (k * a) j < 2^31 := by
      rw [ih j (fun l hl => prev l (Nat.le_trans hl hj))]
      exact prev j hj
    rw [Nat.succ_mul k a, Nat.succ_mul k (lane a i), lane_add (k * a) a i hka ha,
      ih i prev]

theorem lane_shl (s a i : Nat) (h : ∀ j ≤ i, 2^s * lane a j < 2^31) :
    lane (a <<< s) i = 2^s * lane a i := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm a (2^s)]
  exact lane_mul (2^s) a i h

end Sun.Sieve

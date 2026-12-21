import Q494.PChoose

namespace Q494

theorem inert_choose (p r j : ℕ) [Fact p.Prime] (hr : r < p) (hj : j < p) :
    ((p-1-r).choose j : ZMod p)^4 = ((j+r).choose r : ZMod p)^4 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hn : (j : ZMod p) + 1 ≠ 0 := by
      rw [← Nat.cast_succ, Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hj
    have h := congrArg (fun x : ℤ => (x : ZMod p)) (pChoose_step (p-1-r) j)
    have g := congrArg (fun x : ℤ => (x : ZMod p)) (pChoose_down (j+r) r)
    dsimp only at h g
    push_cast at h g
    have he : ((p-1-r : ℕ) : ZMod p) = -1 - r := by
      rw [Nat.cast_sub (by omega : r ≤ p-1), Nat.cast_sub (by omega : 1 ≤ p),
        Nat.cast_one, ZMod.natCast_self, zero_sub]
    rw [he, show (-1 : ZMod p) - r - j = -((j : ZMod p) + r + 1) by ring] at h
    rw [show (j : ZMod p) + r + 1 - r = j + 1 by ring] at g
    rw [Nat.succ_add]
    apply mul_left_cancel₀ (pow_ne_zero 4 hn)
    rw [← mul_pow, ← mul_pow, h, ← g, mul_pow, mul_pow,
      ih (by omega)] <;> ring

end Q494

